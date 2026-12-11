(** Gilbarg and Trudinger (2001), Lemmas 7.2–7.3 and §7.6, pp. 149–154.
    Use the same scalar regularisation for all first-order
    derivatives and combine the coordinate errors into one norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric FiniteCoordinates NormDifferentialUP
  NormDifferentialLocal NormClassOneUP NormRegularity
  EuclideanLebesgueDimensions ContinuousMultilinearSealed NormHigherMultiPartialUP
  SmoothingKernelSealed SmoothingDilationSealed
  FinitePositiveRadiusCutoff
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  TotalScalarLpAlmostEquality TotalScalarLpNormLaws MeasureLpAlmostEquality
  AdmissibleDeformationRectifiableRestriction SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative LocalMollification SobolevTraceGradientApproximation
  SobolevClassicalGradient SobolevGradientLength.
From GT2001 Require Import MollificationFirstPartial.
From GT2001 Require Import MollificationSobolevInterior.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Convergence.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation E := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation phi := (@SmoothingKernel.value R n).
Local Notation psi := (@SmoothingDilation.value R n phi).
Local Notation ev := (fun i => @ContinuousMultilinear.evaluation R i X R^o NX NS GX GS).
Local Notation ZN := (fun i => @ContinuousMultilinear.norm R i X R^o NX NS GX GS).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation V h := (@gt_7_3_interior_domain R n U h).
Local Notation nu := (measure_restrict Leb (U : set T)).
Variables (A : set T) (p r : R).
Hypotheses (hAM : measure_measurable Leb A) (hr : 0 < r) (hA : A `<=` V r).
Local Notation mu := (measure_restrict Leb A).
Local Notation ha := (measure_restrict_is_measure hm A).
Local Notation L m t := (total_scalar_lp m t%:E).
Local Notation N m t := (finite_total_scalar_lp_norm m t%:E).
Variables (f : X -> R) (w : 'I_n -> X -> R).
Local Notation W x := ([ffun j => w j x] : X).

Section MixedExponents.
Variable t : R.

Theorem gt_7_6_mollification_gradient_converges_mixed :
  (0 < n)%N -> 1 < t -> 1 < p -> L nu t f ->
  (forall j, L nu p (w j) /\ @has_weak_derivative R n U hU 1%N
    (gt_one_coordinate_multiindex j) f (w j)) ->
  exists (g : R -> X -> R) (D : R -> X -> Hom X R^o),
    (forall h, 0 < h -> is_norm_class_one_field NX NS (V h) (g h) (D h)) /\
    forall epsilon, 0 < epsilon -> exists delta, 0 < delta /\ forall h, 0 < h -> h < delta ->
      (L mu t (fun x => g h x-f x) /\ N mu t (fun x => g h x-f x) < epsilon) /\
      (L mu p (fun x => NX (gt_classical_gradient (D h) x-W x)) /\
       N mu p (fun x => NX (gt_classical_gradient (D h) x-W x)) < epsilon) /\
      forall j, L mu p (fun x => gt_classical_gradient (D h) x j-w j x).
Proof.
move=> hn ht hp hf hw.
pose Int (f0 : X -> R) h y b := is_measure_subset_integral Leb (U : set T)
  (real_total_integrand (fun z => f0 z*psi h (y-z))) b%:E.
have hExist j : exists b : (R -> X -> R)*(R -> X -> R),
    (forall h, 0 < h -> norm_class_all_orders GX GS (V h) (b.1 h) /\
      forall y, V h y -> Int f h y (b.1 h y) /\
        has_norm_multi_partial NX ev ZN (V h) (b.1 h) (gt_one_coordinate_multiindex j) y (b.2 h y)) /\
    forall e, 0 < e -> exists d, 0 < d /\ forall h, 0 < h -> h < d ->
      (L mu t (fun x => b.1 h x-f x) /\ N mu t (fun x => b.1 h x-f x) < e) /\
      (L mu p (fun x => b.2 h x-w j x) /\ N mu p (fun x => b.2 h x-w j x) < e).
  have [g [q [hC hNear]]] := @gt_7_6_mollification_partial_converges_mixed R n 1%N
    U hU hUM A p r hAM hr hA t (gt_one_coordinate_multiindex j) f (w j)
    ht hp hf (hw j).1 (hw j).2.
  exists (g,q); split; last exact: hNear.
  move=> h hh; split; first exact: (hC h hh).1.
  move=> y hy; have [hi [_ hd]] := (hC h hh).2 y hy.
  exact: conj hi hd.
have [b hb] := choice hExist.
pose j0 : 'I_n := Ordinal hn.
pose g h := (b j0).1 h.
have hDerivative h : exists D0 : X -> Hom X R^o,
    0 < h -> is_norm_class_one_field NX NS (V h) (g h) D0.
  case: (pselect (0<h))=> hh; last by exists (fun _ => 0); move=> hBad; exfalso; exact: hh hBad.
  have [D0 hD0] := (@norm_class_firstP R X R^o NX NS GX GS (V h) (g h)).1 (((hb j0).1 h hh).1 1%N).
  by exists D0.
have [D hD] := choice hDerivative.
exists g,D; split=> //.
move=> epsilon he.
pose e := epsilon/(n.+1%:R).
have heE : 0 < e by rewrite /e divr_gt0 ?ltr0n.
have hEach j : exists d, 0 < d /\ forall h, 0 < h < d ->
    (L mu t (fun x => (b j).1 h x-f x) /\ N mu t (fun x => (b j).1 h x-f x) < e) /\
    (L mu p (fun x => (b j).2 h x-w j x) /\ N mu p (fun x => (b j).2 h x-w j x) < e).
  have [d [hd hE]] := (hb j).2 e heE.
  exists d; split=> // h /andP [hh hSmall]; exact: hE.
have [d [hd hSmall]] := finite_common_positive_radius_bound hEach.
exists (Num.min d r); split; first by rewrite lt_min hd hr.
move=> h hh; rewrite lt_min=> /andP [hhd hhr].
have hH : 0 < h < d by rewrite hh hhd.
have hV : A `<=` V h.
  move=> x hx; have [s [hs hS]] := @hA x hx.
  by exists s; split; [exact: lt_trans hhr hs|exact: hS].
have hIdent j x : V h x -> g h x = (b j).1 h x.
  move=> hx; exact: EFin_inj (measure_integral_unique
    (((hb j0).1 h hh).2 x hx).1 (((hb j).1 h hh).2 x hx).1).
have hCoord j x : A x -> gt_classical_gradient (D h) x j = (b j).2 h x.
  move=> hx.
  have hxV := @hV x hx.
  have hDg := @norm_class_one_differential R X R^o NX NS (V h) (g h) (D h) (hD h hh) x hxV.
  have hDj := @norm_differential_domain_agreement R X R^o NX NS GX
    (V h) (g h) ((b j).1 h) x (D h x) (hIdent j) hDg.
  rewrite /gt_classical_gradient ffunE.
  exact (@gt_7_3_first_partial_differential R n (V h) ((b j).1 h) j x ((b j).2 h x) (D h x)
    hDj (((hb j).1 h hh).2 x hxV).2).
have hF := (hSmall h hH j0).1.
have heLess : e < epsilon.
  rewrite /e ltr_pdivrMr ?ltr0n //.
  rewrite -[epsilon in X in X < _]mulr1 (ltr_pM2l he) ltr1n.
  exact: hn.
split; first exact: conj hF.1 (lt_trans hF.2 heLess).
pose F x := gt_classical_gradient (D h) x-W x.
have hErrL j : L mu p (fun x => (b j).2 h x-w j x) := (hSmall h hH j).2.1.
have hErrN j : N mu p (fun x => (b j).2 h x-w j x) < e := (hSmall h hH j).2.2.
have hComponent j : L mu p (fun x => F x j) /\ N mu p (fun x => F x j) < e.
  pose a x := (b j).2 h x-w j x.
  pose b0 x := F x j.
  have hEq : measure_almost_everywhere mu [set x : T | a x=b0 x].
    apply: (@measure_almost_everywhere_mono R T mu ha _ _ _
      (@measure_restrict_almost_everywhere_set R T Leb hm A))=> x hx.
    change ((b j).2 h x-w j x = (gt_classical_gradient (D h) x-W x) j).
    have ex : (gt_classical_gradient (D h) x-W x) j =
        gt_classical_gradient (D h) x j-w j x by rewrite !ffunE.
    by rewrite ex (hCoord j x hx).
  have hAlmost : measure_almost_equal mu (total_scalar_function a) (total_scalar_function b0).
    apply: (@measure_almost_everywhere_mono R T mu ha _ _ _ hEq)=> x hx.
    exists (a x); split=> //; by rewrite hx.
  have hL := @measure_lp_function_almost_equal R T R^o NS GS mu ha p _ _
    ((@total_scalar_lp_finite_equivalence R T mu ha p a).1 (hErrL j)) hAlmost.
  have hL' := (@total_scalar_lp_finite_equivalence R T mu ha p b0).2 hL.
  split=> //.
  change (N mu p b0 < e).
  rewrite /finite_total_scalar_lp_norm -(@total_scalar_lp_norm_almost_equal R T mu ha p%:E
    a b0 (hErrL j) hL' hEq).
  exact: (hErrN j).
have hLen := @gt_sobolev_gradient_length_lp R T n mu ha p (ltW hp) F (fun j => (hComponent j).1).
split; last first.
  move=> j; have eComponent : (fun x => gt_classical_gradient (D h) x j-w j x) =
      (fun x : T => F x j) by apply: funext=> x; rewrite /F !ffunE.
  by rewrite eComponent; exact: (hComponent j).1.
split=> //.
have hpE : (1%:E <= p%:E)%E by rewrite lee_fin ltW.
have hZ j : L mu p (fun x : T => (0:X) j).
  have -> : (fun x : T => (0:X) j) = (fun _ : T => 0%R).
    by apply: funext=> x; rewrite ffunE.
  exact: (@total_scalar_lp_zero R T mu ha p%:E hpE).
have hSum := @gt_sobolev_gradient_length_difference R T n mu ha p (ltW hp)
  F (fun _ => 0) (fun j => (hComponent j).1) hZ.
have eLen : (fun x : T => NX (F x) - NX (0:X)) = (fun x : T => NX (F x)).
  by apply: funext=> x; rewrite inner_norm0 subr0.
rewrite eLen in hSum.
apply: le_lt_trans hSum _.
have hSmallSum : (\sum_(j : 'I_n) N mu p (fun x => F x j-(0:X) j)) <= \sum_(j : 'I_n) e.
  apply: ler_sum=> j _.
  have ee : (fun x : T => F x j-(0:X) j) = (fun x : T => F x j).
    have hZj : (0:X) j = 0 by rewrite ffunE.
    by apply: funext=> x; rewrite hZj subr0.
  by rewrite ee; exact: ltW (hComponent j).2.
apply: le_lt_trans hSmallSum _.
rewrite sumr_const card_ord -mulr_natr /e mulrAC ltr_pdivrMr ?ltr0n //.
by rewrite (ltr_pM2l he) ltr_nat.
Qed.
End MixedExponents.

Theorem gt_7_6_mollification_gradient_converges :
  (0 < n)%N -> 1 < p -> L nu p f ->
  (forall j, L nu p (w j) /\ @has_weak_derivative R n U hU 1%N
    (gt_one_coordinate_multiindex j) f (w j)) ->
  exists (g : R -> X -> R) (D : R -> X -> Hom X R^o),
    (forall h, 0 < h -> is_norm_class_one_field NX NS (V h) (g h) (D h)) /\
    forall epsilon, 0 < epsilon -> exists delta, 0 < delta /\ forall h, 0 < h -> h < delta ->
      (L mu p (fun x => g h x-f x) /\ N mu p (fun x => g h x-f x) < epsilon) /\
      (L mu p (fun x => NX (gt_classical_gradient (D h) x-W x)) /\
       N mu p (fun x => NX (gt_classical_gradient (D h) x-W x)) < epsilon) /\
      forall j, L mu p (fun x => gt_classical_gradient (D h) x j-w j x).
Proof.
move=> hn hp hf hw.
exact: (@gt_7_6_mollification_gradient_converges_mixed p hn hp hp hf hw).
Qed.
End Convergence.
