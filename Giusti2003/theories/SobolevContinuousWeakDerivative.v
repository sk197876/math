(** Giusti (2003), section 3.4, Theorem 3.12. Continuous
    representatives of a value and its weak first partials give
    the classical differential. Use locally uniform approximation
    of the differentiated mollifications and Federer 3.1.24. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormInequalities InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom Biorthogonal FieldCoordinateFunctional
  EllipticScalarGradient EllipticScalarWordModuli FiniteCoordinates EuclideanCoordinateMetric
  NormDifferentialUP NormDifferentialLocal NormLinearDomainLaws NormClassOneUP NormOpenDomainLaws NormClassOneRestriction NormClassHigherRestriction NormUniformDifferentialLimit
  EllipticCompactDifferentialLimit FiniteNormEquivalence SmoothCompactSet
  MeasureUP MeasureRestriction TotalScalarLpUP ReciprocalSequenceLimits
  ExtendedRealOrderLimit.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation LocalMollification.
From Giusti2003 Require Import SobolevContinuousWeakApproximation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevContinuousWeakDerivative.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation H := (Hom X R^o).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation hH := (@elliptic_scalar_gradient_productP R m).
Local Notation NH := (inner_norm hH).
Local Notation XT := (real_norm_metric_space GX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Variable U : set X.
Variable p : R.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set E)) (hp : 1 < p).
Local Notation C0 f := (norm_class_zero NX NS setT f).
Local Notation C1 W f D := (is_norm_class_one_field NX NS W f D).
Local Notation L f := (total_scalar_lp (measure_restrict Leb (U : set E)) p%:E f).
Local Notation Diff W f x D := (has_norm_differential NX NS W f x D).

Theorem giusti_3_12_continuous_weak_derivative (u : X -> R^o) (w : 'I_m -> X -> R^o) :
  C0 u -> L u ->
  (forall i, C0 (w i) /\ L (w i) /\ has_weak_derivative hU (gt_one_coordinate_multiindex i) u (w i)) ->
  exists D : X -> H, C1 U u D /\ (forall x i, D x (e i)=w i x).
Proof.
move=> hu0 hu hW.
pose D x := (\sum_(i : 'I_m) w i x*: @field_coordinate_functional R m i : H).
have hCoord x i : D x (e i)=w i x.
  rewrite /D hom_sumE (bigD1 i) //= ?hom_scaleE.
  change ((w i x*e i i + \sum_(j | j != i) (w j x*: @field_coordinate_functional R m j) (e i))%R = w i x).
  have e0 : (\sum_(j | j != i) (w j x*: @field_coordinate_functional R m j) (e i)) = 0.
    apply: big1=> j hj; rewrite ?hom_scaleE.
    change (w j x*((e i) j)=0).
    by rewrite /coordinate_basis ffunE (negbTE hj) mulr0.
  by rewrite e0 addr0 /coordinate_basis ffunE eqxx mulr1.
pose S := Num.sqrt (m%:R : R).
have hS : 0 <= S := sqrtr_ge0 _.
have hB (F : H) (t : R) : 0 <= t -> (forall i, `|F (e i)| <= t) ->
    forall v, `|F v| <= (S*t)*NX v.
  move=> ht hFt v.
  apply: le_trans (@elliptic_scalar_gradient_apply_bound R m F v) _.
  exact: (@ler_wpM2r R _ (inner_norm_nonnegative hX v) _ _
    (@elliptic_scalar_gradient_coordinates_bound R m F t ht hFt)).
have hScale eps : 0 < eps -> 0 < eps/(1+S) /\ S*(eps/(1+S)) <= eps.
  move=> he.
  have hD0 := ltr_leD ltr01 hS.
  rewrite add0r in hD0.
  split; first exact: divr_gt0 he hD0.
  rewrite mulrA (@ler_pdivrMr R _ _ _ hD0) [S*eps]mulrC (ler_pM2l he).
  have h := lerD (ltW (@ltr01 R)) (lexx S).
  by rewrite add0r in h.
have hDActual x (hx : U x) : Diff U u x (D x).
  have [t [ht hT]] := @hU x hx.
  pose r := t / 4.
  have hr : 0 < r by rewrite /r divr_gt0 ?ltr0n.
  have h2r : r < 2*r.
    rewrite -{1}[r]mul1r (ltr_pM2r hr).
    by change (is_true ((1%:R : R) < 2%:R)); rewrite ltr_nat.
  have h3r : 3*r < t.
    rewrite /r mulrA ltr_pdivrMr ?ltr0n // [t*4]mulrC (ltr_pM2r ht).
    by change (is_true ((3%:R : R) < 4%:R)); rewrite ltr_nat.
  pose V y := NX (y-x) < r.
  pose K0 := [set y : XT | NX (y-x) <= r].
  have hK0 : compact K0 := @finite_norm_closed_ball_compact R X m e (@coordinate_basisP R m) NX GX x r.
  pose K := @Build_smooth_compact_set R X NX GX setT K0 (fun _ _ => Logic.I) hK0.
  have hVK : V `<=` K0 by move=> y hy; exact: ltW hy.
  have hInterior : K0 `<=` @gt_7_3_interior_domain R m U r.
    move=> y hy; exists (2*r); split=> // z hz.
    have e0 : z-x=(z-y)+(y-x) by rewrite addrA subrK.
    have hZ := inner_norm_triangle hX (z-y) (y-x).
    have hSum := lerD hz (hy : NX (y-x) <= r).
    have e1 : 2*r+r=3*r by ring.
    have hZn : NX (z-x) < t.
      by rewrite e0; apply: le_lt_trans (le_trans hZ hSum) _; rewrite e1.
    have h := hT (z-x) hZn.
    by rewrite addrC subrK in h.
  have hVU : V `<=` U.
    move=> y hy; have [l [hl hL0]] := @hInterior y (@hVK y hy).
    apply: hL0.
    by rewrite subrr inner_norm0; exact: ltW (lt_trans hr hl).
  pose eps j := ((j.+1%:R : R)^-1).
  have he j : 0 < eps j by rewrite /eps invr_gt0 ltr0n.
  have hChoice j : exists q : (X -> R^o)*(X -> H), C1 setT q.1 q.2 /\
      (forall y, K0 y -> `|q.1 y-u y| < eps j) /\
      (forall y i, K0 y -> `|q.2 y (e i)-w i y| < eps j).
    have [f [Df h]] := @giusti_3_12_continuous_weak_uniform_approximation R m U p r K hU hUM hp hr hInterior
      u w hu0 hu hW (eps j) (he j).
    by exists (f,Df).
  have [g hg] := choice hChoice.
  have hVi y : V y -> norm_domain_interior NX V y :=
    @norm_open_ball_domain_interior R X NX GX x r y.
  have hDiff j y (hy : V y) : Diff V (g j).1 y ((g j).2 y).
    exact: (@norm_differential_restrict R X R^o NX NS setT V _ y _
      (fun _ _ => Logic.I) (@hVi y hy)
      (@norm_class_one_differential R X R^o NX NS setT _ _ (hg j).1 y Logic.I)).
  have hRecip eta : 0 < eta -> exists j, forall k, (j<=k)%N -> eps k < eta.
    move=> heta.
    have hLim := @reciprocal_natural_order_limit R.
    have [j hj] := hLim.2 eta%:E ltac:(by rewrite lte_fin).
    by exists j=> k hk; move: (hj k hk); rewrite lte_fin.
  have hConv := @norm_open_ball_convex R X NX GX x r.
  have hxV : V x by rewrite /V subrr inner_norm0.
  apply: (@elliptic_differential_extend_neighbourhood R X R^o NX NS U V u x (D x) hVU).
  apply: (@norm_uniform_differential_limit R X R^o NX NS GX GS V
    (fun j => (g j).1) (fun j => (g j).2) u D hConv hDiff _ _ _ x hxV).
  - move=> y _; exists (NH (D y)); split.
    + exact: inner_norm_nonnegative.
    exact: elliptic_scalar_gradient_apply_bound.
  - move=> y hy eta hEta.
    have [j hj] := @hRecip eta hEta.
    by exists j=> k hk; exact: lt_trans ((hg k).2.1 y (hVK y hy)) (hj k hk).
  move=> eta hEta.
  have [hPos hBound] := hScale eta hEta.
  have [j hj] := @hRecip (eta/(1+S)) hPos.
  exists j=> k hk y hy v.
  have hEntries i : `|((g k).2 y-D y) (e i)| <= eta/(1+S).
    change (`|(g k).2 y (e i)-D y (e i)| <= eta/(1+S)).
    rewrite hCoord.
    exact: ltW (lt_trans ((hg k).2.2 y i (hVK y hy)) (hj k hk)).
  have h := @hB ((g k).2 y-D y) (eta/(1+S)) (ltW hPos) hEntries v.
  exact: le_trans h (@ler_wpM2r R _ (inner_norm_nonnegative hX v) _ _ hBound).
exists D; split=> //; constructor.
- exact: (@norm_class_zero_open_restriction R X R^o NX NS setT U u
    (fun _ _ => Logic.I) hU hu0).
- exact: hDActual.
move=> x hx eta hEta.
have [hPos hBound] := hScale eta hEta.
have hEach i : exists delta, 0 < delta /\ forall y, NX y < delta ->
    `|w i (x+y)-w i x| < eta/(1+S).
  have [delta [hd hg]] := ((hW i).1 x Logic.I).2 _ hPos.
  by exists delta; split=> // y hy; exact: hg y Logic.I hy.
have [delta hDelta] := choice hEach.
have hMin (s : seq 'I_m) : exists r, 0 < r /\ forall i, i \in s -> r <= delta i.
  elim: s=> [|i s [b [hb hI]]].
  - by exists 1; split; [exact: ltr01|move=> j; rewrite in_nil].
  exists (Num.min (delta i) b); split; first by rewrite lt_min (hDelta i).1 hb.
  move=> j; rewrite in_cons=> /orP[/eqP ->|hj].
  - by rewrite ge_min lexx.
  by apply: le_trans (hI j hj); rewrite ge_min lexx orbT.
have [r [hr hR]] := hMin (enum 'I_m).
exists r; split=> // y _ hy v.
have hEntries i : `|(D (x+y)-D x) (e i)| <= eta/(1+S).
  change (`|D (x+y) (e i)-D x (e i)| <= eta/(1+S)).
  rewrite !hCoord.
  have hRi : r <= delta i by apply: hR; rewrite mem_enum.
  exact: ltW ((hDelta i).2 y (lt_le_trans hy hRi)).
have h := @hB (D (x+y)-D x) (eta/(1+S)) (ltW hPos) hEntries v.
exact: le_trans h (@ler_wpM2r R _ (inner_norm_nonnegative hX v) _ _ hBound).
Qed.
End SobolevContinuousWeakDerivative.
