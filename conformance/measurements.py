"""Shared source accounting and per-operation gates for the comparison reports."""


def soro_sources(entries):
    """Include private implementation files once per measurement."""
    sources = {}
    for entry in entries:
        sources[entry] = None
        if entry.parent.parts[-2:] == ("examples", "swap") and entry.name in {"swap.soro", "sdk_swap.soro"}:
            sources[entry.parents[2] / "packages/exchange/settle.soro"] = None
    return list(sources)


def check_costs(label, metrics):
    for metric, (soro, rust) in metrics.items():
        if soro > rust:
            raise SystemExit(f"{label} {metric}: Soro {soro} exceeds Rust {rust}")


def stellar_measurements(log):
    rows = {}
    for line in log.splitlines():
        if "MEASURE," not in line:
            continue
        case, op, lang, *values = line.split("MEASURE,", 1)[1].split(",")
        pair = rows.setdefault((case, op), {})
        if lang not in ("soro", "rust") or lang in pair:
            raise SystemExit(f"Unexpected measurement: {line}")
        pair[lang] = list(map(int, values))
    for (case, op), pair in rows.items():
        if len(pair) != 2:
            raise SystemExit(f"{case}.{op}: incomplete pair")
        names = ("bytes", "cpu", "memory", "reads", "writes")
        check_costs(f"{case}.{op}", {name: (a, b) for name, a, b in
                                    zip(names, pair["soro"], pair["rust"], strict=True)})
    return rows
