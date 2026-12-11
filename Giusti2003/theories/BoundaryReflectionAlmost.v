(** Giusti (2003), Lemma 3.4, pp. 95–96. An almost everywhere
    statement on the upper half-ball holds after folding both open
    halves, since reflection preserves the restricted measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure.
From Giusti2003 Require Import BoundaryReflectionGeometry.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryReflectionAlmost.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_3_4_flat_reflection R n).
Local Notation fold := (@giusti_3_4_flat_fold R n).
Variable r : R.
Local Notation B := [set x : E | NX x < r].
Local Notation U := [set x : E | NX x < r /\ 0 < x ord0].
Local Notation V := [set x : E | NX x < r /\ x ord0 < 0].
Local Notation O := [set x : E | NX x < r /\ x ord0=0].
Local Notation mu W := (measure_restrict Leb W).

Theorem giusti_3_4_even_reflection_almost (P : set E) :
  measure_almost_everywhere (mu U) P ->
  measure_almost_everywhere (mu B) [set x : E | x ord0 <> 0 /\ P (fold x)].
Proof.
move=> hP.
pose Ep := U `&` (~` P).
pose En := V `&` ((Q : E -> E) @^-1` (~` P)).
have hEn : Leb En = 0%E.
  change (mu V ((Q : E -> E) @^-1` (~` P)) = 0)%E.
  rewrite -(@giusti_3_4_reflection_measure R n r) /measure_pushforward.
  have e : (Q : E -> E) @^-1` ((Q : E -> E) @^-1` (~` P)) = (~` P).
    apply: funext=> x.
    change ((~` P) (Q (Q x)) = (~` P) x).
    by rewrite (@giusti_3_4_flat_reflectionK R n x).
  by rewrite e.
have hEp : Leb Ep = 0%E := hP.
have hO := @giusti_3_4_flat_face_null R n r.
have hNull := @measure_null_union R E Leb hLeb _ _ (@measure_null_union R E Leb hLeb _ _ hEp hEn) hO.
rewrite /measure_almost_everywhere /measure_restrict.
apply: (@measure_null_subset R E Leb hLeb _ _ _ hNull)=> x [hB hx].
case: (eqVneq (x ord0) 0)=> [he|hN]; first by right; split.
left.
case: (ltP (x ord0) 0)=> hd.
- right; split; first exact (conj hB hd).
  move=> h; apply: hx; split; first by apply/eqP.
  by rewrite /giusti_3_4_flat_fold hd.
left; split.
- split; first exact hB.
  by rewrite lt_neqAle eq_sym hN.
move=> h; apply: hx; split; first by apply/eqP.
by rewrite /giusti_3_4_flat_fold (le_gtF hd).
Qed.
End BoundaryReflectionAlmost.
