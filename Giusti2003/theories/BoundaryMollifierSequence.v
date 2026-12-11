(** Giusti (2003), section 8.5 and Theorem 10.3. To transfer
    first weak derivatives of the gradient through the inverse
    chart, choose the standard interior mollifier approximation
    of Gilbarg–Trudinger Theorem 7.6 on each compact patch. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerMetric InnerNorm InnerNormInequalities InnerProductUP HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP NormClassOneUP NormClassOneRestriction
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm ExtendedRealOrderLimit
  ReciprocalSequenceLimits RealErrorOrderLimit.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  MollificationGradientConvergence LocalMollification SobolevClassicalGradient.
From Giusti2003 Require Import BoundaryTangentialGradientMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryMollifierSequence.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set XT.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set E)).
Variables (A : set E) (r : R).
Local Notation V h := (@gt_7_3_interior_domain R m U h).
Hypotheses (hAM : measure_measurable Leb A) (hr : 0 < r) (hA : A `<=` V r).
Local Notation mu := (measure_restrict Leb A).
Local Notation hm := (measure_restrict_is_measure hLeb A).
Local Notation nu := (measure_restrict Leb (U : set E)).
Local Notation lp gamma := (total_scalar_lp gamma (2:R)%:E).
Local Notation N f := (finite_total_scalar_lp_norm mu (2:R)%:E f).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation grad D := (@gt_classical_gradient R m D).
Variables (f : X -> R) (w : 'I_m -> X -> R).
Local Notation W x := ([ffun j => w j x] : X).

Lemma giusti_10_3_mollification_fixed_domain_open x :
  V r x -> norm_domain_interior NX (V r) x.
Proof.
move=> [s [hs hS]].
pose d := (s-r)/2.
have hd : 0 < d by rewrite /d divr_gt0 ?ltr0n // subr_gt0.
have eD : d+d = s-r by rewrite /d; field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
exists d; split=> // v hv.
pose y := x+v.
have hy : NX (y-x) < d by rewrite /y [x+v]addrC addrK.
change (V r y).
exists (r+d); split; first by rewrite ltrDl.
move=> z hz; apply: hS.
have hTri := @inner_norm_triangle R X _ hX (z-y) (y-x).
have e : z-x = (z-y)+(y-x) by rewrite addrA subrK.
rewrite e.
apply: le_trans hTri _.
have e' : r+d+d = s by rewrite -addrA eD addrC subrK.
by rewrite -e'; exact: lerD hz (ltW hy).
Qed.

Theorem giusti_10_3_mollification_quadratic_sequence :
  (0 < m)%N -> lp nu f ->
  (forall j, lp nu (w j) /\ @has_weak_derivative R m U hU 1%N
    (gt_one_coordinate_multiindex j) f (w j)) ->
  exists (f_j : nat -> X -> R) (D_j : nat -> X -> Hom X R^o) (a b : nat -> R),
    (forall j, is_norm_class_one_field NX NS (V r) (f_j j) (D_j j)) /\
    (forall j, lp mu (fun x => f_j j x-f x) /\ I (fun x => (f_j j x-f x)^+2) (a j)) /\
    (forall j, lp mu (fun x => NX (grad (D_j j) x-W x)) /\
      I (fun x => (NX (grad (D_j j) x-W x))^+2) (b j) /\
      forall i, lp mu (fun x => grad (D_j j) x i-w i x)) /\
    Lim a /\ Lim b.
Proof.
move=> hmpos hf hw.
have hp : (1:R) < 2 by rewrite ltr1n.
have [q [D [hClass hErr]]] := @gt_7_6_mollification_gradient_converges R m U hU hUM A 2 r
   hAM hr hA f w hmpos hp hf hw.
pose eps j : R := (j.+1%:R)^-1.
have hPos j : 0 < eps j by rewrite /eps invr_gt0 ltr0n.
have hNear j : exists h, 0 < h /\ h < r /\
  (lp mu (fun x => q h x-f x) /\ N (fun x => q h x-f x) < eps j) /\
  (lp mu (fun x => NX (grad (D h) x-W x)) /\ N (fun x => NX (grad (D h) x-W x)) < eps j) /\
  forall i, lp mu (fun x => grad (D h) x i-w i x).
  have [d [hd hB]] := hErr (eps j) (hPos j).
  pose h := Order.min r d / 2.
  have hd0 : 0 < Order.min r d by rewrite lt_min hr hd.
  have hh : 0 < h by rewrite /h divr_gt0 ?ltr0n.
  have hmin : h < Order.min r d by rewrite /h ltr_pdivrMr ?ltr0n // mulrDr !mulr1 ltrDl.
  have /andP[hrh hdh] : (h < r) && (h < d) by rewrite -lt_min.
  exists h; split=> //; split=> //.
  exact: (hB h hh hdh).
have [h hH] := choice hNear.
pose a j := (N (fun x => q (h j) x-f x))^+2.
pose b j := (N (fun x => NX (grad (D (h j)) x-W x)))^+2.
exists (fun j => q (h j)), (fun j => D (h j)), a,b; split.
- move=> j.
  have hSub x (hx : V r x) : V (h j) x.
    have [s [hs hS]] := hx.
    by exists s; split; first exact: lt_trans (hH j).2.1 hs.
  exact: (@norm_class_one_field_open_restriction R X R^o NX NS (V (h j)) (V r) _
    _ hSub (@giusti_10_3_mollification_fixed_domain_open) (hClass (h j) (hH j).1)).
have hUj j := @giusti_10_3_scalar_lp_quadratic_moment R E mu hm (fun x => q (h j) x-f x) (hH j).2.2.1.1.
have hDj j := @giusti_10_3_scalar_lp_quadratic_moment R E mu hm (fun x => NX (grad (D (h j)) x-W x))
  (hH j).2.2.2.1.1.
split.
- move=> j; exact: (conj (hH j).2.2.1.1 (hUj j).1).
split.
- move=> j; exact: (conj (hH j).2.2.2.1.1 (conj (hDj j).1 (hH j).2.2.2.2)).
have limit (z : nat -> R) : (forall j, 0 <= z j /\ z j < eps j) ->
    Lim (fun j => (z j)^+2).
  move=> hz.
  apply: reciprocal_natural_error_limit=> j.
  have h0 := (hz j).1.
  have hE := ltW (hz j).2.
  have hE1 : eps j <= 1 by rewrite /eps invf_le1 ?ler1n ?ltr0n.
  rewrite ger0_norm ?sqr_ge0 // expr2.
  apply: le_trans (@ler_wpM2l R (z j) h0 _ _ (le_trans hE hE1)) _.
  by rewrite mulr1.
split; apply: limit=> j.
- exact: (conj (hUj j).2 (hH j).2.2.1.2).
exact: (conj (hDj j).2 (hH j).2.2.2.1.2).
Qed.
End BoundaryMollifierSequence.
