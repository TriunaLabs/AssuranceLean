"""Render the calibration replay to a self-contained SVG and an editable draw.io graph."""
import argparse
from base64 import b64encode
from contextlib import closing
from html import escape
import json
from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory
import xml.etree.ElementTree as ET

from diagrams import Cluster, Diagram, Edge
from diagrams.custom import Custom

from case_history import Ledger
from records import read


TENANT = "north"
WORKFLOWS = {"machineRelease": "Machine releases", "batchAcceptance": "Batch acceptances"}
INK = "#183b49"
TEAL = "#126963"
AMBER = "#964d0c"
BLUE = "#285892"
SVG = "http://www.w3.org/2000/svg"
XLINK = "http://www.w3.org/1999/xlink"

# Original domain symbols used by Diagrams' Custom nodes.
SYMBOLS = {
    "notice": '<path d="M10 28h7l14 7V11l-14 7h-7z M14 28l3 10h5l-3-9 M36 18l4-3 M37 24h5 M36 30l4 3"/>',
    "certificate": '<path d="M12 7h20l5 5v12 M12 7v32h12 M18 15h11 M18 21h8"/>'
                   '<circle cx="32" cy="29" r="6"/><path d="m28 34-1 8 5-3 5 3-1-8"/>',
    "measurement": '<path d="M8 33a17 17 0 1 1 32 0z M12 24h3 M17 15l2 3 M31 15l-2 3 M36 24h-3 M24 28l5-8"/>'
                   '<circle cx="24" cy="28" r="2"/>',
    "decision": '<path d="M29 7H12v33h24V14z M28 8v8h7 M17 23h12 M17 29h5 M24 33l3 3 7-8"/>',
}


def symbol(directory, kind, color):
    path = directory / f"{kind}-{color[1:]}.svg"
    if not path.exists():
        path.write_text(f'<?xml version="1.0" encoding="UTF-8"?>\n'
                        f'<svg xmlns="{SVG}" width="38pt" height="38pt" viewBox="0 0 48 48">'
                        f'<rect width="48" height="48" rx="12" fill="{color}"/>'
                        f'<g stroke="white" fill="none" stroke-width="2.2" stroke-linecap="round" '
                        f'stroke-linejoin="round">{SYMBOLS[kind]}</g></svg>', encoding="utf-8")
    return path


def icon_node(directory, key, kind, color, title, lines):
    label = f'<B><FONT POINT-SIZE="16">{escape(title)}</FONT></B>'
    label += "".join(f"<BR/>{escape(line)}" for line in lines)
    return Custom(f"<{label}>", symbol(directory, kind, color).as_posix(), nodeid=key,
                  tooltip="\n".join([title, *lines]), fontcolor=INK, width="2.35",
                  height=str(0.85 + 0.22 * len(lines)), imagescale="false", imagepos="tc")


def elbow_routes(layout):
    """Anchor connectors at the visible icons, centered in their wider label boxes."""
    routes = {}
    workflow_top = max(float(item["bb"].split(",")[3]) for item in layout["objects"] if "bb" in item)
    for edge in layout["edges"]:
        source, target = (layout["objects"][edge[end]] for end in ("tail", "head"))
        sx, sy = map(float, source["pos"].split(","))
        tx, ty = map(float, target["pos"].split(","))
        # Leave room for two distinct arrowheads on the certificate icon.
        offset = (-9 if sx < tx else 9) if target["name"] == "certificate" else 0
        entry = 0.5 + offset / (72 * float(target["width"]))
        tx += offset
        bottom = sy - 36 * float(source["height"])
        top = ty + 36 * float(target["height"])
        bend = (bottom + workflow_top) / 2 if source["name"] == "certificate" else (bottom + top) / 2
        routes[source["name"], target["name"]] = (sx, bottom, tx, top, bend, entry)
    return routes


def portable_svg(path, routes):
    ET.register_namespace("", SVG)
    ET.register_namespace("xlink", XLINK)
    tree = ET.parse(path)
    if not tree.findall(f".//{{{SVG}}}image"):
        raise ValueError("Graphviz did not render the custom icons")
    for image in tree.iter(f"{{{SVG}}}image"):
        attr = f"{{{XLINK}}}href"
        encoded = b64encode(Path(image.attrib[attr]).read_bytes()).decode("ascii")
        image.set(attr, "data:image/svg+xml;base64," + encoded)
    for group in tree.findall(f".//{{{SVG}}}g[@class='edge']"):
        title = group.find(f"{{{SVG}}}title").text
        source, target = (end.rsplit(":", 1)[0] for end in title.split("->"))
        sx, bottom, tx, top, bend, _ = routes[source, target]
        tip = -top - 1
        path_data = f"M{sx:.2f},{-bottom + 2:.2f} V{-bend:.2f} H{tx:.2f} V{tip - 6:.2f}"
        group.find(f"{{{SVG}}}path").set("d", path_data)
        points = f"{tx - 3:.2f},{tip - 7:.2f} {tx:.2f},{tip:.2f} {tx + 3:.2f},{tip - 7:.2f}"
        group.find(f"{{{SVG}}}polygon").set("points", points)
    return ET.tostring(tree.getroot(), encoding="utf-8", xml_declaration=True)


def drawio(layout, routes):
    """Use Graphviz positions for native editable vertices, groups and attached connectors."""
    file = ET.Element("mxfile", host="app.diagrams.net")
    page = ET.SubElement(file, "diagram", name="Calibration review", id="calibration")
    model = ET.SubElement(page, "mxGraphModel", grid="1", page="0")
    root = ET.SubElement(model, "root")
    ET.SubElement(root, "mxCell", id="0")
    ET.SubElement(root, "mxCell", id="1", parent="0")
    top = float(layout["bb"].split(",")[3])
    parents = {}
    for item in layout["objects"]:
        key = str(item["_gvid"] + 2)
        if "bb" in item:
            left, bottom, right, upper = map(float, item["bb"].split(","))
            x, y, w, h = left, top - upper, right - left, upper - bottom
            parent = "1"
            label = item["label"]
            style = ("rounded=1;verticalAlign=top;align=center;spacing=6;fontStyle=1;"
                     f"fillColor={item['bgcolor']};strokeColor={item['pencolor']};")
            for child in item["nodes"]:
                parents[child] = (key, x, y)
        else:
            parent, dx, dy = parents.get(item["_gvid"], ("1", 0, 0))
            cx, cy = map(float, item["pos"].split(","))
            w, h = float(item["width"]) * 72, float(item["height"]) * 72
            x, y = cx - w / 2 - dx, top - cy - h / 2 - dy
            label = item["tooltip"]
            icon = b64encode(Path(item["image"]).read_bytes()).decode("ascii")
            style = ("shape=label;rounded=1;fillColor=#ffffff;strokeColor=none;"
                     "imageWidth=36;imageHeight=36;imageAlign=center;imageVerticalAlign=top;"
                     "spacingTop=36;whiteSpace=wrap;align=center;verticalAlign=middle;"
                     f"image=data:image/svg+xml,{icon};")
        cell = ET.SubElement(root, "mxCell", id=key, parent=parent, value=label,
                             vertex="1", style=style + f"fontColor={INK};fontSize=14;")
        ET.SubElement(cell, "mxGeometry", x=f"{x:.2f}", y=f"{y:.2f}", width=f"{w:.2f}",
                      height=f"{h:.2f}", attrib={"as": "geometry"})
    for edge in layout["edges"]:
        key = tuple(layout["objects"][edge[end]]["name"] for end in ("tail", "head"))
        sx, _, tx, _, bend, entry = routes[key]
        cell = ET.SubElement(root, "mxCell", id=f"e{edge['_gvid']}", parent="1", edge="1",
                             source=str(edge["tail"] + 2), target=str(edge["head"] + 2),
                             style="edgeStyle=segmentEdgeStyle;rounded=0;exitX=0.5;exitY=1;"
                                   f"entryX={entry:.6f};entryY=0;endArrow=block;strokeWidth=2;"
                                   f"strokeColor={edge['color']};")
        geometry = ET.SubElement(cell, "mxGeometry", relative="1", attrib={"as": "geometry"})
        if sx != tx:
            points = ET.SubElement(geometry, "Array", attrib={"as": "points"})
            for x in (sx, tx):
                ET.SubElement(points, "mxPoint", x=f"{x:.2f}", y=f"{top - bend:.2f}")
    ET.indent(file)
    return ET.tostring(file, encoding="utf-8", xml_declaration=True)


def render(ledger, output):
    notices = []
    for name, title, color in [("interval", "Correction", AMBER), ("withdrawal", "Withdrawal", BLUE)]:
        seq, _, event = ledger.event("correction", TENANT, name)
        affected = {hit["id"] for hit in ledger.impact(TENANT, name)}
        notices.append((title, color, seq, event["correction"], affected))

    decisions = []
    for identifier in sorted(set.union(*(affected for _, _, _, _, affected in notices))):
        decision = ledger.explain(TENANT, identifier)
        measurement = decision["evidence"]["measurement"]
        if any(measurement["certificate"] != notice["revision"] for _, _, _, notice, _ in notices):
            raise ValueError("The two notices must address the measurement's calibration revision")
        decisions.append(decision)

    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        stem = directory / "calibration-impact"
        with Diagram("Calibration review", filename=str(stem), direction="TB", show=False,
                     outformat="svg", graph_attr={"label": "", "pad": "0.15", "nodesep": "0.20",
                                                  "ranksep": "0.85", "splines": "ortho"},
                     node_attr={"fontname": "Arial", "fontsize": "13"},
                     edge_attr={"penwidth": "1.6", "arrowsize": "0.70",
                                "tailport": "s", "headport": "n"}) as graph:
            certificate = icon_node(directory, "certificate", "certificate", TEAL, "Calibration certificate",
                                    [f"{TENANT} · {decisions[0]['evidence']['certificate']['instrument']}"])
            for title, color, seq, notice, affected in notices:
                start, stop = notice["since"], notice["stop"]
                window = f"Ticks {start}–{stop - 1}" if stop is not None else f"Tick {start} onward"
                source = icon_node(directory, title.lower(), "notice", color, title,
                                   [f"Sequence {seq} · {len(affected)} flagged", window])
                source >> Edge(color=color) >> certificate

            for workflow, label in WORKFLOWS.items():
                with Cluster(label, graph_attr={"bgcolor": "#f0f6f5", "pencolor": "#aac6c3", "margin": "14",
                                                "labeljust": "c",
                                                "fontname": "Arial", "fontsize": "16", "fontcolor": INK}):
                    for decision in sorted(decisions, key=lambda d: d["original"]["receipt"]["sequence"]):
                        if decision["workflow"] != workflow:
                            continue
                        receipt = decision["original"]["receipt"]
                        identifier = receipt["id"]
                        m = decision["evidence"]["measurement"]
                        reading = icon_node(directory, f"reading-{identifier}", "measurement", TEAL,
                                            f"Reading at tick {m['measuredAt']}", [f"Measured value {m['value']}"])
                        flags = [title for title, _, _, _, affected in notices if identifier in affected]
                        color = AMBER if "Correction" in flags else BLUE
                        result = icon_node(directory, identifier, "decision", color, identifier,
                                           [f"Accepted at sequence {receipt['sequence']}",
                                            "Flagged by", " + ".join(flags)])
                        certificate >> Edge(color=TEAL) >> reading
                        reading >> Edge(color=color) >> result
            layout = json.loads(graph.dot.pipe(format="json0", quiet=True))
        routes = elbow_routes(layout)
        editable = drawio(layout, routes)
        output.write_bytes(portable_svg(stem.with_suffix(".svg"), routes))
        output.with_suffix(".drawio").write_bytes(editable)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("replay_dir", type=Path)
    parser.add_argument("output_svg", type=Path)
    args = parser.parse_args()
    with closing(sqlite3.connect(":memory:")) as db:
        uri = (args.replay_dir / "history.sqlite").resolve().as_uri() + "?mode=ro"
        with closing(sqlite3.connect(uri, uri=True)) as source:
            source.backup(db)
        render(Ledger(db, read(args.replay_dir / "roots.json")), args.output_svg)
