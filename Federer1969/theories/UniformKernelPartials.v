(** Federer (1969), 3.1.11, p. 223, used for 5.2.13, p. 551: partial
    derivatives of a map F of class infinity on an open subset O of
    R^q x R^m = R^(q+m). The iterated coordinate partial derivatives
      D_(i_1) ... D_(i_r) F
    exist on O and are of class infinity there. For fixed p, the
    iterated directional derivatives (3.1.11, p. 223) of the section
    x |-> F(p, x) in the directions e_(i_1), ..., e_(i_r) of R^m are the
    iterated partial derivatives of F with respect to the last m
    coordinates, evaluated at (p, x). In particular they are bounded
    uniformly on every compact subset of O (2.5.10, p. 101). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology normedtype.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct InnerNorm
  HilbertFormCompactness NormClassOneUP NormRegularity
  NormedCurveDerivativeUP NormPartialDerivative NormIteratedDirectionalUP
  NormIteratedDirectionalLaws NormCompactFunctionBound
  SphereIntegralOpenClass SphereIntegralBlock SphereIntegralParametric
  UniformSphereKernel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IteratedPartials.
Variable R : realType.
Variables q m : nat.
Local Notation Q := (R_n R q).
Local Notation X := (R_n R m).
Local Notation Z := (R_n R (q + m)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R (q + m))).
Local Notation hNZ :=
  (inner_norm_real_norm (@euclidean_inner_productP R (q + m))).
Local Notation pr := (@block_pair R q m).
Local Notation e := (@coordinate_basis R m).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Variable O : Z -> Prop.
Hypothesis hO : forall z, O z -> norm_domain_interior NZ O z.
Variable F : Z -> V.
Hypothesis hF : norm_class_all_orders hNZ hNV O F.

(** Source for [iterated_partial]: the iterated partial derivative
    D_(i_1) ... D_(i_r) F of Federer 3.1.11, p. 223, where it exists
    (the value at other points is not specified). *)
Definition iterated_partial (s : seq 'I_(q + m)) : Z -> V :=
  foldr (fun i g => coordinate_partial_value NV g i) F s.

(** Source for [iterated_partial_smooth]: the iterated partial
    derivatives of a map of class infinity on O are of class infinity
    on O, Federer 3.1.11, p. 221. *)
Lemma iterated_partial_smooth (s : seq 'I_(q + m)) :
  norm_class_all_orders hNZ hNV O (iterated_partial s).
Proof.
elim: s=> [|i s ih] //=.
exact: (open_class_partial_smooth i ih).1.
Qed.

(** Source for [iterated_partial_step]: Federer 3.1.11, p. 223:
    D_i (D_(i_1) ... D_(i_r) F) = D_(i, i_1, ..., i_r) F on O. *)
Lemma iterated_partial_step (s : seq 'I_(q + m)) (i : 'I_(q + m)) (z : Z) :
  O z -> has_norm_partial_derivative NV (iterated_partial s) z i
    (iterated_partial (i :: s) z).
Proof.
move=> hz; exact: (open_class_partial_smooth i (iterated_partial_smooth s)).2.
Qed.

(** Source for [iterated_directional_section]: Federer 3.1.11, p. 223.
    For fixed p the iterated directional derivative of
    x |-> F(p, x) in the directions e_(i_1), ..., e_(i_r) of R^m, on
    its domain {x : (p, x) in O}, is the iterated partial derivative of
    F with respect to the coordinates q + i_1, ..., q + i_r. *)
Theorem iterated_directional_section (p : Q) (s : seq 'I_m) (x : X) :
  O (pr p x) ->
  has_norm_iterated_directional NV (fun x => O (pr p x))
    (fun x => F (pr p x)) [seq e i | i <- s] x
    (iterated_partial [seq rshift q i | i <- s] (pr p x)).
Proof.
elim: s x=> [|i s ih] x hx /=; first by split.
exists (fun x' => iterated_partial [seq rshift q i | i <- s] (pr p x')).
split.
  move=> x' z hz.
  have hx' := norm_iterated_directional_domain hz.
  exact: (norm_iterated_directional_unique hNV (ih x' hx') hz).
have [r [hr hBall]] := hO hx.
have hLine t : `|t| < r -> O (pr p (x + t *: e i)).
  move=> ht; rewrite block_pair_basis_last; apply: hBall.
  by rewrite (inner_normZ (@euclidean_inner_productP R (q + m)))
    coordinate_basis_inner_norm mulr1.
split.
  exists r; split=> // t ht.
  exists (iterated_partial [seq rshift q i | i <- s] (pr p (x + t *: e i))).
  exact: ih (hLine t ht).
have hD := iterated_partial_step [seq rshift q i | i <- s] (rshift q i) hx.
move=> eps heps; have [d [hd hb]] := hD eps heps.
exists d; split=> // t ht.
by rewrite block_pair_basis_last; exact: hb.
Qed.

(** Source for [iterated_partial_compact_bound]: Federer 2.5.10,
    p. 101, and 3.1.11, p. 221: on a compact subset K of O every
    iterated partial derivative of F is bounded. *)
Lemma iterated_partial_compact_bound (K : set Z) (s : seq 'I_(q + m)) :
  compact [set z : real_norm_metric_space hNZ | K z] -> K `<=` O ->
  exists B : R, 0 < B /\ forall z, K z -> NV (iterated_partial s z) <= B.
Proof.
move=> hK hKO.
exact: (norm_class_zero_compact_bounded hNV hK hKO
  (norm_class_continuous (iterated_partial_smooth s 0%N))).
Qed.

(** Source for [iterated_directional_compact_bound]: Federer 2.5.10,
    p. 101, and 3.1.11, p. 223, combined: if K is a compact subset of
    O, then for each sequence of directions there is B such that the
    iterated directional derivative of x |-> F(p, x) at x exists and
    has norm at most B whenever (p, x) belongs to K. *)
Theorem iterated_directional_compact_bound (K : set Z) (s : seq 'I_m) :
  compact [set z : real_norm_metric_space hNZ | K z] -> K `<=` O ->
  exists B : R, 0 < B /\ forall p x, K (pr p x) ->
    exists y : V, has_norm_iterated_directional NV (fun x => O (pr p x))
      (fun x => F (pr p x)) [seq e i | i <- s] x y /\ NV y <= B.
Proof.
move=> hK hKO.
have [B [hB hb]] := iterated_partial_compact_bound
  [seq rshift q i | i <- s] hK hKO.
exists B; split=> // p x hpx.
exists (iterated_partial [seq rshift q i | i <- s] (pr p x)); split.
  exact: iterated_directional_section (hKO _ hpx).
exact: hb.
Qed.
End IteratedPartials.
