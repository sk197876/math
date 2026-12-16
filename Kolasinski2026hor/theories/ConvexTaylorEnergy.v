(** MK2, Lemma 7.6. The uniform Hessian bounds yield the coercivity
    and supporting inequality for the autonomous Dirichlet energy. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology num_normedtype
  pseudometric_normed_Zmodule normed_module ring lra.
From Federer Require Import Hom RealNormUP NormMetric NormClassOneUP NormClassZeroTopology
  LocalUniquenessExample RealMetricBackground CurveVariationUP NormDifferentialUP
  ContinuousMultilinearUP ContinuousMultilinearSealed NormHigherDifferentialUP
  NormHigherDifferentialAlongLine NormCurveTaylorIntegral
  ScalarTaylorWeights ScalarTaylorWeightIntegral NormedStieltjesUP
  NormedStieltjesLaws NormedStieltjesUnique StieltjesIntegral StieltjesMonotone
  NormedCurveDerivativeUP NormHigherCurveDerivativeUP.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TaylorEnergy.
Variables (R : realType) (H : lmodType R).
Variable N : H -> R.
Hypothesis hN : is_real_norm N.
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).
Local Notation DN f j x z := (has_norm_higher_differential N ev ZN setT f j x z).
Variables (G : H -> R^o) (D : forall j, H -> Z j).

(** Source for [mk2_7_6_energy_tangent_bounds]: the coercivity and
    convexity for the direct method invoked in MK2 7.6. The weight
    (1-t) in Federer's scalar Taylor formula has integral one half. *)
Theorem mk2_7_6_energy_tangent_bounds (c C : R) :
  (forall j x, DN G j x (D j x)) ->
  norm_class_zero N (ZN 2%N) setT (D 2%N) ->
  (forall x u, c*(N u)^+2 <= ev 2%N [ffun _ : 'I_2 => u] (D 2%N x)
      <= C*(N u)^+2) ->
  forall a u, c*(N u)^+2/2 <= G (a+u)-G a-ev 1%N [ffun _ : 'I_1 => u] (D 1%N a)
      <= C*(N u)^+2/2.
Proof.
move=> hD hDc hDiag a u.
pose F := @higher_line_coefficient R H R^o Z ev D a u.
have hF i (hi : (i<=1)%N) t (_ : setT t) :
    has_norm_differential NS NS setT (F i) t (scalar_coefficient_linear_map (F i.+1 t)).
  exact: (@higher_line_coefficient_derivative R H R^o N NS hN hNS Z ev ZN hZ
    setT G D a u i (fun x _=> hD i x) (fun x _=> hD i.+1 x) t I).
have hF2 := @higher_line_coefficient_continuous R H R^o N NS hN hNS Z ev ZN hZ
  setT D a u 2%N hDc.
have hF0 t : F 0%N t = G (a+t*:u) :=
  @higher_line_coefficient_zero R H R^o N Z ev ZN setT G D a u t (hD 0%N (a+t*:u)).
have hFirst : F 1%N 0 = ev 1%N [ffun _ : 'I_1 => u] (D 1%N a).
  by rewrite /F /higher_line_coefficient scale0r addr0.
have hInt := @norm_curve_taylor_integral R R^o NS hNS setT F 1%N
  (fun t _=> I) hF hF2.
have hW t : scalar_taylor_weight 1%N t = 1-t.
  by rewrite /scalar_taylor_weight expr1 /= divr1.
pose v := G (a+u)-G a-ev 1%N [ffun _ : 'I_1 => u] (D 1%N a).
have hv : F 0%N 1-\sum_(i < 2) (((i`!)%:R)^-1*:F i 0) = v.
  rewrite !big_ord_recl big_ord0 /= !invr1 !scale1r addr0 hFirst.
  by rewrite !hF0 scale0r addr0 scale1r /v opprD addrA.
rewrite hv in hInt.
pose W := scalar_taylor_weight (R:=R) 1%N.
have hFn : continuous (fun t : R^o => (F 2%N t : R^o)).
  move=> t.
  have hc := @norm_class_zero_continuous_at R R^o R^o NS NS hNS hNS setT (F 2%N) t hF2 I.
  exact: (continuous_comp (@scalar_line_to_norm_continuous R t)
    (continuous_comp hc (@scalar_norm_to_line_continuous R (F 2%N t)))).
have hWC : continuous (fun t : R^o => (W t : R^o)).
  move=> t; rewrite /W.
  have hEq : (fun x : R^o => (scalar_taylor_weight 1%N x : R^o)) =
      (fun x : R^o => (1-x : R^o)) by apply: funext=> x; exact: hW x.
  rewrite hEq.
  apply: (@continuousB R R^o R^o (fun _=>1) (fun x=>x) t); first exact: cst_continuous.
  exact: cvg_id.
have hMono (x y : R) : x<=y -> id x<=id y by [].
have hId := @monotone_locally_finite_variation R id hMono.
have hPos t : 0<=t<=1 -> 0<=W t by move=> /andP [_ ht]; rewrite /W hW subr_ge0.
have hDiff (d : R) : continuous (fun t : R^o => (W t*(F 2%N t-d) : R^o)).
  move=> t; apply: (@continuousM R R^o (fun x=>W x) (fun x=>F 2%N x-d) t).
  - exact: hWC t.
  apply: (@continuousB R R^o R^o (F 2%N) (fun _=>d) t); first exact: hFn t.
  exact: cst_continuous.
have hShift d : has_normed_stieltjes_integral NS (fun t=>W t*(F 2%N t-d)) id 0 1 (v-d/2).
  have hDInt := @scalar_taylor_weight_integral_constant R R^o NS hNS d 1%N.
  have hs := normed_stieltjes_integral_subtract hNS hInt hDInt.
  have hJ : (((2`!)%:R:R)^-1 *: (d : R^o)) = d/2 by rewrite /= mulrC.
  rewrite hJ in hs.
  apply: normed_stieltjes_integral_ext _ _ hs=> t //.
  by rewrite /W /= mulrBr.
have hOrd d : stieltjes_integral id (fun t=> W t*(F 2%N t-d)) 0 1 = v-d/2.
  exact: (normed_stieltjes_integral_unique hNS
    (@normed_stieltjes_scalar_agreement R _ id 0 1 hId (hDiff d) ler01) (hShift d)).
apply/andP; split.
- pose d := c*(N u)^+2.
  have hLower t (ht : 0<=t<=1) : 0<=W t*(F 2%N t-d).
    apply: (@mulr_ge0 R (W t) (F 2%N t-d) (hPos t ht)).
    rewrite subr_ge0 /F /higher_line_coefficient /d.
    exact: (andP (hDiag (a+t*:u) u)).1.
  have h := @stieltjes_integral_lower_bound R id hId hMono
    (fun t=> W t*(F 2%N t-d)) 0 0 1 (hDiff d) ler01 hLower.
  rewrite mul0r hOrd subr_ge0 in h.
  exact h.
pose d := C*(N u)^+2.
have hUpper t (ht : 0<=t<=1) : W t*(F 2%N t-d)<=0.
  have hNonpositive : F 2%N t-d <= 0.
    rewrite subr_le0 /F /higher_line_coefficient /d.
    exact: (andP (hDiag (a+t*:u) u)).2.
  have h := @ler_wpM2l R (W t) (hPos t ht) _ _ hNonpositive.
  by rewrite mulr0 in h.
have h := @stieltjes_integral_upper_bound R id hId hMono
  (fun t=> W t*(F 2%N t-d)) 0 0 1 (hDiff d) ler01 hUpper.
rewrite mul0r hOrd subr_le0 in h.
exact h.
Qed.
End TaylorEnergy.
