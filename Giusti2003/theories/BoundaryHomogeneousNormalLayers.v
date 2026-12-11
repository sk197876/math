(** Giusti (2003), Theorem 10.5, p. 354, and subsection 10.2.
    Starting with all tangential derivatives on a common patch,
    recover successive normal derivatives. At each step the next
    normal derivative of the tangential fields commutes with the
    tangential derivative of the next normal field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts FiniteCoordinates InnerNorm InnerMetric RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP EuclideanLebesgueDimensions CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms
  MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevMixedWeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryHomogeneousNormalStep.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHomogeneousNormalLayers.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation norm := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Variable U : set T.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U).
Local Notation mu := (measure_restrict Leb U).
Local Notation LP := (total_scalar_lp mu (2:R)%:E).
Local Notation Weak s := (has_weak_derivative hU (gt_one_coordinate_multiindex s)).
Local Notation D f := (@current_map_differential R m k setT f).
Variables (A : S_m H R^o 2) (mass c M : R).
Hypotheses (hMass : 0 <= mass) (hMassE : mu setT=mass%:E)
  (hc : 0 < c) (hM : 0 <= M) (hA : (norm A <= M%:E)%E)
  (hStrong : is_strong_ellipticity_bound A c).
Local Notation equation F := (forall theta, is_elliptic_system_test U theta ->
  is_measure_integral mu (real_total_integrand (fun x => elliptic_form_value A (F x) (D theta x))) 0%:E).
Local Notation coord F i j := (fun x => F x (e i) j).
Local Notation entry u j := (fun x : X => (u x : Y) j).
Local Notation next_u F := (fun w x => F w x (e ord0)).
Local Notation Values := (seq 'I_n -> X -> Y).
Local Notation Gradients := (seq 'I_n -> X -> H).

Definition giusti_10_5_homogeneous_normal_layer d (u : Values) (F : Gradients) :=
  (forall w, (size w <= d)%N -> equation (F w) /\
    forall i j, LP (coord (F w) i j) /\ Weak i (entry (u w) j) (coord (F w) i j)) /\
  (forall w s, (size w < d)%N -> forall i j,
    Weak (lift ord0 s) (coord (F w) i j) (coord (F (s::w)) i j)).

Theorem giusti_10_5_homogeneous_normal_layer_step d (u : Values) (F : Gradients) :
  giusti_10_5_homogeneous_normal_layer d.+1 u F ->
  exists G : Gradients,
    (forall w, (size w <= d)%N -> forall i j, Weak ord0 (coord (F w) i j) (coord (G w) i j)) /\
    giusti_10_5_homogeneous_normal_layer d (next_u F) G.
Proof.
move=> [hF hTF].
pose next w (G : X -> H) := (size w <= d)%N ->
  (forall i j, LP (coord G i j) /\ Weak ord0 (coord (F w) i j) (coord G i j) /\
    Weak i (coord (F w) ord0 j) (coord G i j)) /\ equation G.
have total w : exists G, next w G.
  case: (leqP (size w) d)=> hSize.
  - have hNow := hF w (leq_trans hSize (leqnSn d)).
    have hQ s i j : LP (coord (F (s::w)) i j) /\
        Weak (lift ord0 s) (coord (F w) i j) (coord (F (s::w)) i j).
      exact (conj ((hF (s::w) hSize).2 i j).1 (@hTF w s hSize i j)).
    have [G [hG [_ hEq]]] := @giusti_10_5_homogeneous_normal_step R n k U hU hUM A mass c M
      hMass hMassE hc hM hA hStrong (u w) (F w) (fun s => F (s::w)) hNow.2 hQ hNow.1.
    by exists G=> _.
  by exists (F w)=> h; move: hSize; rewrite ltnNge h.
have [G hG] := choice total.
exists G; split.
- by move=> w hw i j; exact: ((hG w hw).1 i j).2.1.
split.
- move=> w hw; have [hg hEq] := hG w hw.
  by split=> // i j; exact (conj (hg i j).1 (hg i j).2.2).
move=> w s hw i j.
have hw0 := ltnW hw.
have hSw : (size (s::w) <= d)%N := hw.
exact: (@gt_7_3_mixed_coordinate_weak_derivative R m U hU (lift ord0 s) ord0
  (coord (F w) i j) (coord (F (s::w)) i j) (coord (G w) i j) (coord (G (s::w)) i j)
  (@hTF w s (leq_trans hw0 (leqnn d)) i j) ((hG w hw0).1 i j).2.1 ((hG (s::w) hSw).1 i j).2.1).
Qed.

Fixpoint giusti_10_5_homogeneous_normal_chain depth order (u : Values) (F : Gradients)
    (v : Values) (G : Gradients) {struct order} : Prop :=
  if order is t.+1 then
    exists B : Gradients,
      (forall w, (size w <= depth+t)%N -> forall i j, Weak ord0 (coord (F w) i j) (coord (B w) i j)) /\
      giusti_10_5_homogeneous_normal_chain depth t (next_u F) B v G
  else v=u /\ G=F.

Theorem giusti_10_5_homogeneous_iterated_normal_layers d t (u : Values) (F : Gradients) :
  giusti_10_5_homogeneous_normal_layer (d+t)%N u F ->
  exists (v : Values) (G : Gradients),
    giusti_10_5_homogeneous_normal_chain d t u F v G /\
    giusti_10_5_homogeneous_normal_layer d v G.
Proof.
elim: t u F=> [|t ih] u F hLayer.
- exists u,F; rewrite addn0 in hLayer; by split.
rewrite addnS in hLayer.
have [B [hPartial hB]] := @giusti_10_5_homogeneous_normal_layer_step (d+t)%N u F hLayer.
have [v [G [hChain hFinal]]] := @ih (next_u F) B hB.
exists v,G; split; last exact hFinal.
exists B; by split.
Qed.
End BoundaryHomogeneousNormalLayers.
