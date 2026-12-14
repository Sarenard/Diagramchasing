# on fait d'abord un peu hardcodé sur le lemme des 5

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations
from typing import List, Literal, Optional, Union

@dataclass
class Object:
    name: str

@dataclass
class Arrow:
    source: Object
    target: Object
    name: str

@dataclass(frozen=True)
class Element:
    name: str
    obj: Object

@dataclass(frozen=True)
class Image:
    arrow: Arrow
    argument: "Term"

Term = Union[Element, Image]

@dataclass(frozen=True)
class Equality:
    left: Term
    right: Term

@dataclass(frozen=True)
class Exists:
    """Lie la variable dans toutes les propositions du corps."""

    variable: Element
    body: tuple["KnownFact", ...]

KnownFact = Union[Equality, Exists]

@dataclass(frozen=True)
class Condition:
    kind: Literal["exact", "commute", "surjective", "iso", "injective"]
    arrows: tuple[Arrow, ...]
    split_at: Optional[int] = None

    def __post_init__(self) -> None:
        if self.kind == "exact" and len(self.arrows) != 2:
            raise ValueError("An exactness condition requires exactly two arrows.")

    def commutation_paths(self) -> tuple[tuple[Arrow, ...], tuple[Arrow, ...]]:
        split_at = len(self.arrows) // 2 if self.split_at is None else self.split_at
        return self.arrows[:split_at], self.arrows[split_at:]

class Diagram:
    def __init__(self, objects: List[Object], arrows: List[Arrow], conditions: List[Condition]):
        self.objects = objects
        self.arrows = arrows
        self.conditions = conditions
        self.known: list[KnownFact] = []

    def __repr__(self) -> str:
        objects = ", ".join(obj.name for obj in self.objects)
        arrows = [
            f"{arrow.source.name} -{arrow.name}-> {arrow.target.name}"
            for arrow in self.arrows
        ]
        conditions = []
        for condition in self.conditions:
            if condition.kind == "commute":
                left, right = condition.commutation_paths()
                left_names = " -> ".join(arrow.name for arrow in left)
                right_names = " -> ".join(arrow.name for arrow in right)
                conditions.append(f"commute({left_names} == {right_names})")
            else:
                names = ", ".join(arrow.name for arrow in condition.arrows)
                conditions.append(f"{condition.kind}({names})")
        return "\n".join([
            "Diagram(",
            f"    objects=[{objects}],",
            "    arrows=[",
            *(f"        {arrow}," for arrow in arrows),
            "    ],",
            "    conditions=[",
            *(f"        {condition}," for condition in conditions),
            "    ],",
            ")",
        ])

    def generate_all_commutations(self) -> None:
        """Compare les chemins simples et cycles simples de mêmes extrémités."""
        def path_key(path: tuple[Arrow, ...]) -> tuple[tuple[str, str, str], ...]:
            return tuple((arrow.source.name, arrow.target.name, arrow.name) for arrow in path)

        known_relations = {
            frozenset(path_key(path) for path in condition.commutation_paths())
            for condition in self.conditions
            if condition.kind == "commute"
        }
        outgoing = defaultdict(list)
        for arrow in self.arrows:
            outgoing[arrow.source.name].append(arrow)

        for source in outgoing:
            paths_by_target = defaultdict(dict)
            pending = [(source, (), frozenset({source}))]
            while pending:
                current, path, visited = pending.pop()
                for arrow in outgoing.get(current, ()):
                    target = arrow.target.name
                    if target in visited and target != source:
                        continue
                    next_path = (*path, arrow)
                    paths_by_target[target][path_key(next_path)] = next_path
                    if target != source:
                        pending.append((target, next_path, visited | {target}))

            for paths in paths_by_target.values():
                for left_key, right_key in combinations(paths, 2):
                    relation = frozenset((left_key, right_key))
                    if relation in known_relations:
                        continue
                    left, right = paths[left_key], paths[right_key]
                    split_at = None if len(left) == len(right) else len(left)
                    self.conditions.append(Condition("commute", left + right, split_at))
                    known_relations.add(relation)

    def solve(self, condition: Condition) -> bool:
        if condition in self.conditions:
            return True

        match condition:
            case Condition(kind="exact", arrows=(first, second)):
                assert False, "TODO"
            case Condition(kind="commute", arrows=arrows, split_at=split_at):
                assert False, "Unreachable : already guarded"
            case Condition(kind="iso", arrows=(arrow,)):
                inj = self.solve(Condition("injective", arrows))
                surj = self.solve(Condition("injective", arrows))
                return inj and surj
            case Condition(kind="surjective", arrows=(arrow,)):
                assert False, "TODO"
            case Condition(kind="injective", arrows=(arrow,)):
                assert False, "TODO"

        return False

A1, A2, A3, A4, A5 = Object("A1"), Object("A2"), Object("A3"), Object("A4"), Object("A5")
B1, B2, B3, B4, B5 = Object("B1"), Object("B2"), Object("B3"), Object("B4"), Object("B5")

fleches = [
    Arrow(A1, A2, "a1"),
    Arrow(A2, A3, "a2"),
    Arrow(A3, A4, "a3"),
    Arrow(A4, A5, "a4"),
    Arrow(B1, B2, "b1"),
    Arrow(B2, B3, "b2"),
    Arrow(B3, B4, "b3"),
    Arrow(B4, B5, "b4"),
    Arrow(A1, B1, "f1"),
    Arrow(A2, B2, "f2"),
    Arrow(A3, B3, "f3"),
    Arrow(A4, B4, "f4"),
    Arrow(A5, B5, "f5"),
]
fleches_par_nom = {fleche.name: fleche for fleche in fleches}

diagramme_des_cinq = Diagram(
    [A1, A2, A3, A4, A5, B1, B2, B3, B4, B5],
    fleches,
    [
        *[
            Condition("exact", (fleches_par_nom[f"{row}{i}"], fleches_par_nom[f"{row}{i + 1}"]))
            for row in ("a", "b")
            for i in range(1, 4)
        ],
        Condition("surjective", (fleches_par_nom["f1"],)),
        Condition("iso", (fleches_par_nom["f2"],)),
        Condition("iso", (fleches_par_nom["f4"],)),
        Condition("injective", (fleches_par_nom["f5"],)),
    ],
)

diagramme_des_cinq.generate_all_commutations()

objectif_inj = Condition("injective", (fleches_par_nom["f3"],))
objectif_surj = Condition("surjective", (fleches_par_nom["f3"],))

diagramme_des_cinq.solve(objectif_inj)

print(diagramme_des_cinq)
