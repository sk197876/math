(** Giusti (2003), section 10.2, equation (10.25).
    A smooth truncation of the normal affine function is
    zero close to the flat face and agrees with the affine
    function outside a strip.  Its derivative is uniformly
    bounded when the thickness of the strip decreases. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology num_normedtype normed_module lra.
From Federer Require Import RealNormUP NormMetric RealMetricBackground Hom TensorUP
  NormDifferentialUP NormDifferentialLinear NormDifferentialLocalAgreement NormDifferentialDirectional
  NormClassOneUP NormClassOneDirectionalField NormOpenDomainLaws NormRegularity NormRegularityOperations
  NormRegularityBilinear NormHigherCurveDerivativeUP NormCompactFunctionBound NormMetricScaleContinuity
  ContinuousMultilinearSealed ScalarUnitCutoffUP ScalarUnitCutoffSealed ScalarUnitCutoffSmooth
  ScalarHornerDifferential.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalAffineRamp.
Variable R : realType.
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ST := (real_norm_metric_space GS).
Local Notation RT := (real_line_metric R).
Local Notation L c := (@scalar_coefficient_linear_map R R^o c).
Local Notation g := (@ScalarUnitCutoff.value R).

Theorem giusti_10_25_normal_affine_ramp :
  exists (b : R^o -> R^o) (D : R^o -> Hom R^o R^o) (C : R),
    norm_class_all_orders GS GS setT b /\
    is_norm_class_one_field NS NS setT b D /\
    1 <= C /\
    (forall x, x <= 1 -> b x=0) /\
    (forall x, 2 <= x -> b x=x) /\
    (forall x, 2 < x -> D x = L 1) /\
    (forall x, `|b x| <= `|x|) /\
    (forall x, `|D x 1| <= C).
Proof.
pose b (x : R^o) := g (2-x)*x.
have hg := @ScalarUnitCutoff.laws R.
have hgC : norm_class_all_orders GS GS setT g :=
  @scalar_unit_cutoff_class_infinity R
    (fun j => @ContinuousMultilinear.space R j R^o R^o NS NS GS GS)
    (fun j => @ContinuousMultilinear.evaluation R j R^o R^o NS NS GS GS)
    (fun j => @ContinuousMultilinear.norm R j R^o R^o NS NS GS GS)
    (fun j => @ContinuousMultilinear.laws R j R^o R^o NS NS GS GS).
have hL : norm_bounded_linear NS NS (L 1).
  exists 1; split; first exact: ler01.
  move=> x; change (is_true (`|x*1| <= 1 * `|x|)).
  by rewrite mulr1 mul1r.
have hId j : norm_class GS GS setT (fun x : R^o => x) j.
  have h := @norm_class_linear R R^o R^o NS NS GS GS setT (L 1) j
    (fun x _ => norm_full_domain_interior NS x) hL.
  have e : (L 1 : R^o -> R^o)=(fun x : R^o => x) by apply: funext=> x; change (x*1=x); rewrite mulr1.
  by rewrite e in h.
have hConst j : norm_class GS GS setT (fun _ : R^o => (2 : R^o)) j :=
  @norm_class_constant R R^o R^o NS NS GS GS setT 2 j (fun x _ => norm_full_domain_interior NS x).
have hB j : norm_class GS GS setT b j.
  have hG := norm_class_compose_on (fun _ _ => Logic.I) (norm_class_subtract (hConst j) (hId j)) (hgC j).
  exact: (norm_class_scalar_product hG (hId j)).
have [D hD] := (@norm_class_firstP R R^o R^o NS NS GS GS setT b).1 (hB 1%N).
have hb0 x : x <= 1 -> b x=0.
  move=> hx; rewrite /b (@scalar_unit_cutoff_upper R g hg) ?mul0r // lerBrDl.
  have e : (1:R)+1 = 2 by rewrite -[1+1]mulr2n.
  have h := lerD hx (lexx (1:R)).
  by rewrite e in h.
have hb1 x : 2 <= x -> b x=x.
  by move=> hx; rewrite /b (@scalar_unit_cutoff_lower R g hg) ?subr_le0 // mul1r.
have hd0 x : x < 1 -> D x=0.
  move=> hx; pose r := 1-x.
  have hr : 0 < r by rewrite /r subr_gt0.
  apply: (norm_differential_unique GS GS (@norm_class_one_differential R R^o R^o NS NS setT b D hD x Logic.I)).
  apply: (@norm_differential_local_agreement R R^o R^o NS NS GS setT setT (fun _ => 0) b x 0 r hr (fun _ _ => iff_refl _) _).
  - move=> y hy _; symmetry; apply: hb0.
    have h := le_lt_trans (ler_norm y) hy.
    by apply: ltW; move: h; rewrite /r ltrBrDl.
  exact: (@norm_differential_constant R R^o R^o NS NS GS GS setT x 0 (norm_full_domain_interior NS x)).
have hd1 x : 2 < x -> D x=L 1.
  move=> hx; pose r := x-2.
  have hr : 0 < r by rewrite /r subr_gt0.
  apply: (norm_differential_unique GS GS (@norm_class_one_differential R R^o R^o NS NS setT b D hD x Logic.I)).
  apply: (@norm_differential_local_agreement R R^o R^o NS NS GS setT setT (L 1) b x (L 1) r hr
    (fun _ _ => iff_refl _) _).
  - move=> y hy _; change ((x+y)*1=b (x+y)); rewrite mulr1; symmetry; apply: hb1.
    have hN := ler_norm (-y); rewrite normrN in hN.
    have h := le_lt_trans hN hy.
    by apply: ltW; move: h; rewrite /r; lra.
  exact: (@norm_differential_linear R R^o R^o NS NS GS GS setT x (L 1) (norm_full_domain_interior NS x) hL).
have hId0 : continuous (fun x : RT => (x : ST)).
  apply: (@metric_fixed_lipschitz_continuous R RT ST _ 1 ler01)=> x y.
  by rewrite real_norm_metric_distanceE real_line_metric_distanceE mul1r.
pose K := [set x : ST | x \in `[1,2]].
have hK0 := continuous_compact (continuous_subspaceT hId0) (@segment_compact R 1 2).
have hK : compact K.
  have eK : ((fun x : RT => (x : ST)) @` [set x : RT | x \in `[1,2]])=K.
    apply/seteqP; split=> x; first by move=> [y hy <-].
    by move=> hx; exists x.
  by rewrite -eK.
have hD1 := @norm_class_one_directional_continuous R R^o R^o NS NS GS GS setT b D 1 hD.
have [M [hM hMB]] := @norm_class_zero_compact_bounded R R^o R^o NS NS GS GS setT K
    (fun x => D x 1) hK (fun _ _ => Logic.I) hD1.
pose C := 1+M.
have hC : 1 <= C by rewrite /C lerDl; exact: ltW hM.
exists b,D,C; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split.
- move=> x; have /andP[hg0 hg1] := scalar_unit_cutoff_bounds hg (2-x).
  rewrite /b normrM (ger0_norm hg0).
  have h := @ler_wpM2r R _ (normr_ge0 x) _ _ hg1.
  by rewrite mul1r in h.
move=> x; case: (ltP x 1)=> hx.
- by rewrite hd0 // hom_zeroE normr0; exact: le_trans ler01 hC.
case: (ltP 2 x)=> hx2.
- rewrite hd1 //; change (`|(1:R)*1| <= C).
  by rewrite mulr1 normr1.
have hxK : K x.
  change (is_true (x \in `[1,2])); rewrite in_itv.
  by apply/andP; split; assumption.
have hMC : M <= C by rewrite /C lerDr; exact: ler01.
exact: le_trans (hMB x hxK) hMC.
Qed.
End BoundaryNormalAffineRamp.
