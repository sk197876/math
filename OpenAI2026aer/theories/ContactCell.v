(** OpenAI (2026), Lemma 4.1. The periodic formalism on
    Euclidean space and the choice of a representative in
    the half-open fundamental cell. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Cell.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (metric_product [the metricType R of X]
  [the metricType R of line]).
Local Notation lattice := {ffun 'I_n -> int}.
Variable l : R.

(** Source for [aer_contact_lattice_vector]: blueprint ct:new-conventions.
    The period in every coordinate is l. *)
Definition aer_contact_lattice_vector (z : lattice) : X :=
  [ffun i => (z i)%:~R * l].
Local Notation v := aer_contact_lattice_vector.

(** Source for [aer_contact_periodic_domain]: blueprint ct:new-continuation.
    A continuation set on the torus is represented by its
    periodic lift to Euclidean space. *)
Definition aer_contact_periodic_domain (D : set Y) :=
  forall x s z, D (x,s) -> D (x+v z,s).

(** Source for [aer_contact_periodic_kernel]: blueprint ct:new-conventions.
    Periodicity in the first variable at every scale. *)
Definition aer_contact_periodic_kernel (k : X * line -> line) :=
  forall x s z, k (x+v z,s) = k (x,s).

(** Source for [aer_contact_cell]: blueprint ct:new-conventions.
    This half-open cube contains exactly one point of every class. *)
Definition aer_contact_cell : set X := [set x | forall i, 0 <= x i < l].

(** Source for [aer_contact_cube]: blueprint ct:new-boundary.
    Use the closed cube to retain compactness at the boundary. *)
Definition aer_contact_cube : set X := [set x | forall i, 0 <= x i <= l].
Local Notation cube := aer_contact_cube.
Local Notation Z := (@metric_subset R [the metricType R of X] cube).

(** Source for [aer_contact_index]: blueprint ct:new-conventions.
    The integer index of the cell containing x. *)
Definition aer_contact_index (x : X) : lattice :=
  [ffun i => Num.floor (x i/l)].

(** Source for [aer_contact_reduce]: blueprint ct:new-conventions.
    Subtract the corresponding lattice vector. *)
Definition aer_contact_reduce (x : X) := x - v (aer_contact_index x).

(** Source for [aer_contact_cube_compact]: blueprint ct:new-boundary.
    The cube is a compact Euclidean box. *)
Lemma aer_contact_cube_compact : compact cube.
Proof.
exact (@euclidean_closed_box_compact R n (fun _ => 0) (fun _ => l)).
Qed.

(** Source for [aer_contact_lattice_negate]: blueprint ct:new-conventions.
    Lattice vectors can also be subtracted. *)
Lemma aer_contact_lattice_negate (z : lattice) :
    v [ffun i => -z i] = - v z.
Proof.
by apply/ffunP=> i; rewrite /v !ffunE intrN mulNr.
Qed.

(** Source for [aer_contact_cell_sub]: blueprint ct:new-conventions.
    The half-open cube is contained in the compact set of
    representatives. *)
Lemma aer_contact_cell_sub : aer_contact_cell `<=` cube.
Proof.
move=> x hx i; have /andP[xp xl] := hx i.
by rewrite xp (ltW xl).
Qed.

Hypothesis lp : 0 < l.

(** Source for [aer_contact_cell_index]: blueprint eq:ct:conv:partition.
    Subtracting v z brings x to the half-open cube exactly
    when z is its cell index. *)
Theorem aer_contact_cell_index (x : X) (z : lattice) :
    aer_contact_cell (x-v z) <-> aer_contact_index x = z.
Proof.
split.
- move=> member; apply/ffunP=> i.
  have hi := member i; rewrite /v !ffunE in hi.
  have [lo up] := andP hi.
  rewrite /aer_contact_index ffunE; apply: floor_def.
  rewrite intrD mulr1z; apply/andP; split.
  + by rewrite ler_pdivlMr //; lra.
  + by rewrite ltr_pdivrMr // mulrDl mul1r; lra.
- move=> <- i; rewrite /v /aer_contact_index !ffunE.
  have /andP[lo up] := Num.Theory.floor_itv (x i/l).
  rewrite ler_pdivlMr // in lo.
  rewrite intrD mulr1z ltr_pdivrMr // mulrDl mul1r in up.
  by apply/andP; split; lra.
Qed.

(** Source for [aer_contact_reduction]: blueprint ct:new-conventions.
    Reduction picks a member of the half-open cube. *)
Lemma aer_contact_reduction x : aer_contact_cell (aer_contact_reduce x).
Proof. exact ((@aer_contact_cell_index x _).2 erefl). Qed.

(** Source for [aer_contact_rep]: blueprint ct:new-conventions.
    Regard the chosen representative as a point of the compact cube. *)
Definition aer_contact_rep (x : X) : Z :=
  Sub (aer_contact_reduce x) (mem_set (@aer_contact_cell_sub _ (@aer_contact_reduction x))).

(** Source for [aer_contact_rep_val]: blueprint ct:new-conventions.
    Its value in Euclidean space is the reduced point. *)
Lemma aer_contact_rep_val x : val (aer_contact_rep x) = aer_contact_reduce x.
Proof. by rewrite /aer_contact_rep SubK. Qed.

(** Source for [aer_contact_kernel_rep]: blueprint ct:new-smoothing.
    Reduction of the spatial argument of a measure has no
    effect on a periodic convolution. *)
Lemma aer_contact_kernel_rep (k : X * line -> line) :
    aer_contact_periodic_kernel k ->
    forall x y s, k (x-val (aer_contact_rep y),s) = k (x-y,s).
Proof.
move=> per x y s.
by rewrite aer_contact_rep_val /aer_contact_reduce opprB addrA addrAC per.
Qed.
End Cell.
