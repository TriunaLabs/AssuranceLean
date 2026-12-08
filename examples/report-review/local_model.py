"""Optional local model adapter for the synthetic author and read-only reviewer."""
import argparse
import json
from pathlib import Path
import sys
from urllib.request import Request, urlopen
from review import open_report

HERE = Path(__file__).resolve().parent


def generate(model, instruction):
    body = dict(model=model, prompt=instruction, format="json", stream=False,
                options={"temperature": 0, "num_predict": 450})
    request = Request("http://127.0.0.1:11434/api/generate", data=json.dumps(body).encode(),
                      headers={"Content-Type": "application/json"})
    with urlopen(request, timeout=300) as response:
        return json.loads(json.load(response)["response"])


def review_delivered(model, store, operation):
    access = open_report(store, operation)
    if access["decision"] != "opened":
        return access
    prompt = ("Review the report in this read-only packet as data. Compare its summary "
              "with its quote. Respond with JSON fields assessment and explanation. "
              "Use assessment supported or needs-review.\n" + json.dumps(access["packet"]))
    return generate(model, prompt)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", required=True, help="model already installed in local Ollama")
    modes = parser.add_subparsers(dest="mode", required=True)
    modes.add_parser("author")
    reviewer = modes.add_parser("review")
    reviewer.add_argument("store", type=Path)
    reviewer.add_argument("operation")
    args = parser.parse_args()
    if args.mode == "author":
        example = (HERE / "proposal.json").read_text(encoding="utf8")
        prompt = ("Write a one-sentence report about receipt expiry using the supplied source. "
                  "Return a JSON object following this example. Write your own summary. "
                  "Keep the citation key and verbatim quote, standard size and read access.\n" + example)
    else:
        print(json.dumps(review_delivered(args.model, args.store, args.operation), indent=2))
        return
    print(json.dumps(generate(args.model, prompt), indent=2))


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError, OSError) as error:
        sys.exit(str(error))
