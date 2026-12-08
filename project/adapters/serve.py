"""Read-only local static-route provider. Port zero allocates a fresh loopback port."""
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import sqlite3
import sys
from contextlib import closing
from urllib.parse import unquote, urlsplit

def server(database, port):
    uri = Path(database).resolve().as_uri()+"?mode=ro"
    class Handler(BaseHTTPRequestHandler):
        def do_GET(self):
            parts = urlsplit(self.path).path.split("/")
            if len(parts) != 4 or parts[1] != "sites":
                self.send_error(404)
                return
            tenant, subject = (unquote(s, errors="strict") for s in parts[2:])
            with closing(sqlite3.connect(uri,uri=True)) as db:
                row = db.execute("SELECT body FROM active_sites WHERE tenant=? AND subject=?",
                                 (tenant,subject)).fetchone()
            if row is None:
                self.send_error(404)
                return
            body = row[0].encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type","text/html; charset=utf-8")
            self.send_header("Content-Length",str(len(body)))
            self.end_headers()
            self.wfile.write(body)
    return ThreadingHTTPServer(("127.0.0.1",port),Handler)

if __name__ == "__main__":
    with server(sys.argv[1],int(sys.argv[2])) as http:
        print(http.server_port,flush=True)
        http.serve_forever()
