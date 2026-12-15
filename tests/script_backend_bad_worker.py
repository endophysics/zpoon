#!/usr/bin/env python3
"""Deliberately malformed replies for the ScriptBackend component test."""
import json
import sys

for line in sys.stdin:
    requests = json.loads(line)
    request = requests[0]
    index = request["identity"]["index"]
    row = {"request": request, "result": "00" * 32}
    if index == 3:
        row["request"]["identity"]["occurrence"] += 1
    elif index == 4:
        print("[]", flush=True)
        continue
    elif index == 5:
        print(json.dumps([row, row]), flush=True)
        continue
    elif index == 6:
        row["result"] = "00"
    elif index == 7:
        print('[{"request":' + json.dumps(request) + ',"result":"' + "00" * 32 + '","result":"' + "00" * 32 + '"}]', flush=True)
        continue
    elif index == 8:
        row["extra"] = True
    print(json.dumps([row]), flush=True)
