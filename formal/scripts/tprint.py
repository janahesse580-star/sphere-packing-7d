"""Source generation for kernel-replayed subdivisions."""

import json

from tsearch import out

A = ["first", "second", "third"]
labels = {
    "X": "left",
    "Y": "right",
    "I": "infeasible",
    "Z": "empty",
    "D": "price",
    "F": "fine",
    "V": "coarse",
}


def render(node):
    a = node[0]
    if type(a) == int:
        return f"(.split .{A[a]}\n{render(node[1])}\n{render(node[2])})"
    v = "." + labels[a]
    if len(node) > 1:
        v = "(" + v + " " + " ".join(map(str, node[1:])) + ")"
    return "(.leaf " + v + ")"


def entries(n):
    return 1 if type(n[0]) != int else entries(n[1]) + entries(n[2])


def path(s, z, init):
    for a, d in z:
        init = f"(step {s} .{A[a]} {['false', 'true'][d]} {init})"
    return init


def name(p):
    s, r, i, j, k = p
    return f"{s}{i}{j}{k}"


def plan(p):
    return json.loads((out / f"{name(p)}.json").read_text())["tree"]
