(** Menne (2013), Lemma 3.21, p. 742. Smooth-data form of
    the cutoff lemma. It retains the order, dimension dependence,
    Taylor polynomial, equality of derivatives, and uniform
    oscillation bound used by MK2 Lemma 7.4. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra ring.
From Federer Require Import Hom TensorUP LinearBasis InnerProductUP
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP NormClassOneUP NormRegularity
  NormRegularityOperations NormRegularityBilinear NormSmoothFields
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearSealed
  NormHigherDifferentialUP NormHigherDifferentialUnique NormHigherDifferentialArithmetic
  NormJetUP NormJet NormJetSealed PolynomialFunctions.
From Menne2013 Require Import TaylorCutoffProfile TaylorCutoffProfileBounds
  TaylorCutoffFunction TaylorPolynomialTop TaylorJetDerivativeBounds TaylorCutoffLeibniz.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TaylorCutoff.
Variable R : realType.
Variable H : lmodType R.
Variable B : H -> H -> R.
Hypothesis hB : is_inner_product B.
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).
Local Notation DN f j x z := (has_norm_higher_differential N ev ZN setT f j x z).
Local Notation CN f := (norm_class_all_orders hN hNS setT f).

(** Source for [menne_3_21_smooth]: Menne (2013), Lemma 3.21.
    The input s bounds the printed oscillation on the closed ball.
    The resulting functions use the Taylor construction of the proof. *)
Theorem menne_3_21_smooth n (e : 'I_n -> H) (he : is_basis e) k :
  exists Gamma : R, 0 < Gamma /\
  forall Psi a delta s,
    CN Psi -> 0 < delta -> 0 <= s ->
    forall D : forall j, H -> Z j,
      (forall j x, DN Psi j x (D j x)) ->
      (forall j, norm_class_zero N (ZN j) setT (D j)) ->
      (forall x, N (x-a) <= delta -> ZN k (D k x-D k a) <= s) ->
      exists (P : PolynomialFunction H R^o) (G : H -> R) (E : forall j, H -> Z j),
        is_norm_jet_polynomial N ev ZN setT Psi k a P /\
        G = menne_taylor_replacement B P Psi a delta /\
        CN G /\
        (forall j x, DN G j x (E j x)) /\
        (forall j x, N (x-a) <= delta / 2 -> E j x = D j x) /\
        (forall x, delta <= N (x-a) -> (G x : R^o) = P x) /\
        forall x, ZN k (E k x-D k a) <= Gamma*s.
Proof.
have [C hC] := choice (fun j => @menne_taylor_cutoff_scaled_bounds R H B hB n e he j).
pose Gamma := 1 + \sum_(j<k.+1) ('C(k,k-j))%:R * ((2:R)^+(k-j) * C (k-j)%N).
have hC0 j : 0 <= C j := ltW (hC j).1.
have hGpos : 0 < Gamma.
  apply: ltr_pwDl; first exact: ltr01.
  apply: sumr_ge0=> j _.
  exact: mulr_ge0 (ler0n R _) (mulr_ge0 (exprn_ge0 _ (ler0n R 2)) (hC0 _)).
exists Gamma; split; first exact hGpos.
move=> Psi a delta s hPsi hd hs D hD hDc hOsc.
pose P := @NormJet.value R H R^o N NS hN hNS Z ev ZN hZ setT Psi k a (D k a) (hD k a).
have hP := @NormJet.laws R H R^o N NS hN hNS Z ev ZN hZ setT Psi k a (D k a) (hD k a).
have hPc : CN P := norm_jet_class_infinity hN hNS hZ hP.
have [A hA] := @norm_smooth_fields_exist R H R^o N NS hN hNS setT P hPc.
have hTop x : DN P k x (D k a) :=
  @menne_taylor_polynomial_top R H N hN Psi k a (D k) P (hD k) hP x.
pose U := menne_taylor_cutoff B a delta.
pose Q x : R^o := Psi x-P x.
pose V x : R := U x*Q x.
pose G := menne_taylor_replacement B P Psi a delta.
have hUc : CN U := @menne_taylor_cutoff_smooth R H B hB a delta.
have hQc j : norm_class hN hNS setT Q j :=
  @norm_class_subtract R H R^o N NS hN hNS setT Psi P j (hPsi j) (hPc j).
have hVc j : norm_class hN hNS setT V j :=
  @norm_class_scalar_product R H R^o N NS hN hNS setT U Q j (hUc j) (hQc j).
have hGc : CN G := @menne_taylor_replacement_smooth R H B hB P Psi a delta hPc hPsi.
have [J hJ] := @norm_smooth_fields_exist R H R^o N NS hN hNS setT Q hQc.
have [T hT] := @norm_smooth_fields_exist R H R^o N NS hN hNS setT V hVc.
have [E hE] := @norm_smooth_fields_exist R H R^o N NS hN hNS setT G hGc.
have ha j x := (hA j).1 x I.
have hj j x := (hJ j).1 x I.
have ht j x := (hT j).1 x I.
have he' j x := (hE j).1 x I.
have hSum : (fun x => Q x + P x) = Psi.
  apply: funext=> x; by rewrite /Q subrK.
have hJdiff j x : J j x = D j x-A j x.
  have hh := @norm_higher_differential_field_add R H R^o N NS hN hNS Z ev ZN hZ
    setT j Q P (J j) (A j) (fun y _ => hj j y) (fun y _ => ha j y) x I.
  rewrite hSum in hh.
  have h := norm_higher_differential_unique hN hNS hZ (hD j x) hh.
  by rewrite h addrK.
have hGdiff x : E k x-D k a = T k x.
  have hh := @norm_higher_differential_field_add R H R^o N NS hN hNS Z ev ZN hZ
    setT k P V (fun _=>D k a) (T k) (fun y _=>hTop y) (fun y _=>ht k y) x I.
  change (DN G k x (D k a + T k x)) in hh.
  by rewrite (norm_higher_differential_unique hN hNS hZ (he' k x) hh) [D k a + T k x]addrC addrK.
have hDiffBound j (hj' : (j<=k)%N) x (hx : N (x-a)<=delta) :
    ZN j (J j x) <= s * delta^+(k-j).
  have hsub : (j+(k-j)=k)%N by rewrite addnC subnK.
  have hp : is_norm_jet_polynomial N ev ZN setT Psi (j+(k-j))%N a P by rewrite hsub.
  have [L [hL hBound]] := @menne_taylor_derivative_oscillation_bound R H N hN
    Psi D hD hDc j a (k-j)%N P hp.
  have hab : a+(x-a)=x by rewrite addrC subrK.
  have hSegment t (ht' : 0 <= t <= 1) :
      ZN (j+(k-j))%N (D (j+(k-j))%N (a+t*:(x-a))-D (j+(k-j))%N a) <= s.
    rewrite hsub; apply: hOsc.
    rewrite addrAC subrr add0r inner_normZ (ger0_norm (andP ht').1).
    have hh := ler_wpM2r (inner_norm_nonnegative hB (x-a)) (andP ht').2.
    by move: hh; rewrite mul1r=> hh; exact: le_trans hh hx.
  have hh := hBound (x-a) s hSegment.
  rewrite hab -(norm_higher_differential_unique hN hNS hZ (ha j x) (hL x)) -hJdiff in hh.
  apply: le_trans hh _.
  have h1 : (1:R) <= ((k-j)`!)%:R by rewrite ler1n fact_gt0.
  have hF : 0 < (((k-j)`!)%:R:R) := lt_le_trans ltr01 h1.
  have hN0 := inner_norm_nonnegative hB (x-a).
  have hp0 := mulr_ge0 hs (exprn_ge0 (k-j)%N hN0).
  apply: le_trans _ (ler_wpM2l hs (lerXn2r _ hN0 (ltW hd) hx)).
  rewrite ler_pdivrMr //.
  have hh' := ler_wpM2l hp0 h1.
  by rewrite mulr1 in hh'.
exists P,G,E; split; first exact hP.
split; first reflexivity.
split; first exact hGc.
split; first exact he'.
split.
- move=> j x hx.
  apply: (norm_higher_differential_unique hN hNS hZ (he' j x)).
  exact: (@menne_taylor_replacement_inner R H B hB P Psi a delta hd j x (D j x) hx).2 (hD j x).
split.
- move=> x hx.
  have h8 : (0 : R)<8 := ltr0n R 8.
  have hOut : 7 * delta / 8 < N (x-a).
    apply: lt_le_trans _ hx.
    rewrite (ltr_pdivrMr _ _ h8); nra.
  by rewrite /G /menne_taylor_replacement (@menne_taylor_cutoff_outer R H B hB a delta x hd hOut)
    mul0r addr0.
move=> x; case: (leP (N (x-a)) delta)=> hx; last first.
- have hTheta := (@menne_taylor_replacement_outer R H B hB P Psi a delta hd k x (D k a) (ltW hx)).2 (hTop x).
  rewrite (norm_higher_differential_unique hN hNS hZ (he' k x) hTheta) subrr.
  rewrite (real_seminorm_zero (continuous_multilinear_norm_is_norm hNS (hZ k)).1).
  exact: mulr_ge0 (ltW hGpos) hs.
rewrite hGdiff.
have hEU j : ZN j ((projT1 (cid ((hC j).2 a delta hd))) x) <= (2/delta)^+j * C j.
  exact: (projT2 (cid ((hC j).2 a delta hd))).2 x.
pose L j := (projT1 (cid ((hC j).2 a delta hd))) x.
have hL j : DN U j x (L j).
  exact: (projT2 (cid ((hC j).2 a delta hd))).1 x.
have hProd := @menne_taylor_product_derivative_bound R H N hN U Q k x
  L (fun j=>J j x) (T k x) (fun j=>(2/delta)^+j * C j) (fun j=>s*delta^+(k-j))
  (hUc k) (hQc k) (fun j _=>hL j) (fun j _=>hj j x)
  (fun j _=>hEU j) (fun j h=>hDiffBound j h x hx) (ht k x).
apply: le_trans hProd _.
have hAdd : (\sum_(j < k.+1) 'C(k,k-j)%:R * ((2:R)^+(k-j)*C (k-j)%N))*s <= Gamma*s.
  rewrite /Gamma [(_ + _) * s]mulrDl [1*s]mul1r.
  exact: (ler_wpDl hs (lexx _)).
apply: le_trans _ hAdd.
rewrite big_distrl.
apply: ler_sum=> j _.
have hn : delta^+(k-j)!=0 := expf_neq0 _ (lt0r_neq0 hd).
have hr : ((2/delta)^+(k-j)*C (k-j)%N)*(s*delta^+(k-j)) =
    ((2:R)^+(k-j)*C (k-j)%N)*s.
  rewrite exprMn exprVn.
  have h' : (2:R)^+(k-j) * (delta^+(k-j))^-1 * C (k-j)%N *
      (s * delta^+(k-j)) =
      ((2:R)^+(k-j)*C (k-j)%N)*s*((delta^+(k-j))^-1*delta^+(k-j)) by ring.
  by rewrite h' mulVf // mulr1.
by rewrite hr mulrA.
Qed.
End TaylorCutoff.
