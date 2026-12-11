(** Federer (1969), 4.2.26, p. 431. Each finite cut of one
    cubical homotopy step is continuous in the actual flat
    size modulo nu. Use the integral decomposition of p. 423
    and the homotopy formula of 4.2.2. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal lra.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentMassBasic CurrentMassFiniteAlgebra CurrentSliceFlatLength
  CurrentVariationSubadditive
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentInclusions
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentAlgebra TopologicalGroupUP
  CubicalRetraction CubicalRetractionSymmetry EuclideanClosedSupportTube
  DeformationTheoremAdmissible DeformationTheoremWeight
  FlatChainsModNuSize
  NuDeformationOrdinaryLinear NuDeformationCompactImages.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationCompactStepFlat.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable K L : smooth_compact_set hNX Full.
Variable a : X.
Hypothesis ha : @cubical_unit_cube R n a.
Variables k i : nat.
Hypothesis hk : (k <= n)%N.
Hypothesis hki : (k <= i)%N.
Hypothesis hi : (i <= n)%N.
Variable c : R.
Hypothesis hc : 0 < c.
Hypothesis hCut : forall x, smooth_compact_carrier K x ->
  c <= @cubical_retraction_weight R n k (x + a).
Hypothesis hL : forall x,
  @euclidean_closed_support_tube R n (smooth_compact_carrier K) (2 * n%:R) x ->
  norm_domain_interior NX (smooth_compact_carrier L) x.
Variables nu m : nat.
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation massBase p := (@CurrentMass.value R h2 n p Full hFull).
Local Notation intSource p :=
  (@is_integral_current_supported_in R h2 n Full hFull p K).
Local Notation rectSource p :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K).
Local Notation rectTarget p :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull L).
Local Notation flatMod K0 p := (@nu_flat_size R h2 n Full hFull K0 nu p).
Local Notation push ix p := (@deformation_push R h2 n k ix a p).
Local Notation step p := (@deformation_step R h2 n k i a p).
Local Notation pushCoeff p := ((n%:R ^+ p * c^-1 ^+ p)%R : R).
Local Notation stepCoeff p := ((n%:R ^+ p.+1 * c^-1 ^+ p)%R : R).
Local Notation cf :=
  (1 + stepCoeff m + pushCoeff m.+1 + pushCoeff m.+1 + stepCoeff m.+1).

(** Source for [nu_deformation_supported_natmul]: the original
    integral subgroup of 4.1.24, p. 381, contains each natural
    multiple. This is used to absorb the nu correction of the
    flat decomposition in 4.2.26, p. 431. *)
Local Lemma nu_deformation_supported_natmul p (T : C p) q :
  intSource p T -> intSource p (T *+ q).
Proof.
move=> hT; elim: q => [|q hQ].
  by rewrite mulr0n; exact: integral_current_zero_supported.
rewrite mulrS.
exact: integral_current_add_supported.
Qed.

(** Source for [nu_deformation_compact_step_add]: addition on a
    finite cut, by the admissible homotopy linearity of 4.2.2,
    p. 397, used in Federer 4.2.26, p. 431. *)
Local Lemma nu_deformation_compact_step_add p (T S : C p) :
  intSource p T -> intSource p S -> step p (T + S) = step p T + step p S.
Proof.
move=> hT hS.
have admT := @nu_deformation_compact_admissible R h2 n hn K a k c
  hc hCut p T hT.
have admS := @nu_deformation_compact_admissible R h2 n hn K a k c
  hc hCut p S hS.
have hTS : intSource p (1 *: T + S).
  by rewrite scale1r; exact: integral_current_add_supported hT hS.
have admTS := @nu_deformation_compact_admissible R h2 n hn K a k c
  hc hCut p _ hTS.
have e := @nu_deformation_step_linear R h2 n hn k i a p 1 T S
  hk hki hi admT admS admTS.
by rewrite !scale1r in e.
Qed.

(** Source for [nu_deformation_compact_step_natmul]: the cubical
    homotopy preserves actual nu multiples in the proof of
    Federer 4.2.26, p. 431. *)
Local Lemma nu_deformation_compact_step_natmul p (T : C p) q :
  intSource p T -> step p (T *+ q) = step p T *+ q.
Proof.
move=> hT; elim: q => [|q ih].
  by rewrite !mulr0n deformation_step_zero.
rewrite !mulrS (nu_deformation_compact_step_add hT
  (nu_deformation_supported_natmul q hT)).
by rewrite ih.
Qed.

(** Source for [nu_deformation_compact_step_flat_bound]: the
    modulo-nu flat continuity of the ordinary step restricted
    to compact positive weight, using the homotopy formula of
    4.2.2 and the integral terms of Federer 4.2.26, pp. 423, 431. *)
Lemma nu_deformation_compact_step_flat_bound (T : C m) :
  intSource m T ->
  (flatMod L m.+1 (step m T) <= cf%:E * flatMod K m T)%E.
Proof.
move=> hT.
have hTF := rectifiable_current_is_integral_flat_supported
  (integral_current_is_rectifiable_supported hT).
have hF := @nu_flat_size_fin_num R h2 n Full hFull K nu m T hTF.
pose fval := fine (flatMod K m T).
have eF : flatMod K m T = fval%:E := esym (fineK hF).
have hN : 0 <= (n%:R : R) by exact: ler0n.
have hInv : 0 <= c^-1 by rewrite invr_ge0 ltW.
have coeffNonnegative p q : 0 <= n%:R ^+ p * c^-1 ^+ q.
  exact: mulr_ge0 (exprn_ge0 _ hN) (exprn_ge0 _ hInv).
have hPush p := coeffNonnegative p p.
have hStep p := coeffNonnegative p.+1 p.
have hc1 : 0 < cf.
  have := hPush m.+1; have := hStep m; have := hStep m.+1; lra.
apply/lee_addgt0Pr=> e he.
pose eta := e / cf.
have heta : 0 < eta by rewrite /eta divr_gt0.
have [A [B [Q [hA [hB [hQ [eT hMass]]]]]]] :=
  @federer_4_2_26_integral_choice R h2 n Full hFull K nu m T hTF eta heta.
have [hIA hIB] := @federer_4_2_26_integral_terms R h2 n Full hFull K nu
  m T A Q B hT hA hB hQ eT.
have hBd := integral_current_boundary_supported hIB.
have hQn := nu_deformation_supported_natmul nu hQ.
have hAdB := @nu_deformation_compact_admissible R h2 n hn K a k c
  hc hCut m.+1 B hIB.
have [hHA hMHA] := @nu_deformation_compact_step_bound R h2 n hn K L
  a ha k hk c hc hCut hL i m A hki hi hIA.
have [hHB hMHB] := @nu_deformation_compact_step_bound R h2 n hn K L
  a ha k hk c hc hCut hL i m.+1 B hki hi hIB.
have [hHQ _] := @nu_deformation_compact_step_bound R h2 n hn K L
  a ha k hk c hc hCut hL i m Q hki hi hQ.
have [hFB hMFB] := @nu_deformation_compact_push_bound R h2 n hn K L
  a ha k hk c hc hCut hL i m.+1 B hki (leqW hi) hIB.
have [hGB hMGB] := @nu_deformation_compact_push_bound R h2 n hn K L
  a ha k hk c hc hCut hL i.+1 m.+1 B (leqW hki) hi hIB.
pose Res := (step m A + (push i.+1 m.+1 B - push i m.+1 B))%R.
pose Fill := (- step m.+1 B)%R.
pose Mult := step m Q.
have hGrp p := @rectifiable_current_subgroup R h2 n p Full hFull L.
have hRes : rectTarget m.+1 Res :=
  subgroup_mul (hGrp _) hHA (subgroup_mul (hGrp _) hGB
    (subgroup_inv (hGrp _) hFB)).
have hFill : rectTarget m.+2 Fill := subgroup_inv (hGrp _) hHB.
have eH := @deformation_homotopy R h2 n hn k i a m B hk hki hi hAdB.
have eB : step m (bd m B) =
    (push i.+1 m.+1 B - push i m.+1 B) - bd m.+1 (step m.+1 B).
  by rewrite eH addrAC subrr add0r.
have eDecomp : step m T = Res + bd m.+1 Fill + Mult *+ nu.
  rewrite {1}eT (nu_deformation_compact_step_add
    (integral_current_add_supported hIA hBd) hQn).
  rewrite (nu_deformation_compact_step_add hIA hBd)
    (nu_deformation_compact_step_natmul nu hQ) eB /Res /Fill /Mult.
  by rewrite raddfN addrA.
have hCost := @nu_flat_size_lower R h2 n Full hFull L nu m.+1
  (step m T) Res Fill
  (conj hRes (conj hFill (ex_intro _ Mult
    (conj (rectifiable_current_is_integral_flat_supported hHQ) eDecomp)))).
have hMR := @current_mass_subadditive R h2 n m.+1 Full hFull
  (step m A) (push i.+1 m.+1 B - push i m.+1 B).
have hMD := @current_mass_subadditive R h2 n m.+1 Full hFull
  (push i.+1 m.+1 B) (- push i m.+1 B).
rewrite current_mass_negate in hMD.
have hMR' := le_trans hMR (leeD hMHA (le_trans hMD (leeD hMGB hMFB))).
have hSum := leeD hMR' hMHB.
rewrite -/Res -[massBase m.+2 (step m.+1 B)]current_mass_negate -/Fill
  in hSum.
have [x [hx ex]] := current_finite_mass_value
  (rectifiable_current_finite_mass hA).
have [y [hy ey]] := current_finite_mass_value
  (rectifiable_current_finite_mass hB).
have hCoeffA : stepCoeff m <= cf.
  have := hPush m.+1; have := hStep m.+1; lra.
have hCoeffB : pushCoeff m.+1 + pushCoeff m.+1 + stepCoeff m.+1 <= cf.
  have := hStep m; lra.
apply: le_trans hCost _.
apply: le_trans hSum _.
have hA' := ler_wpM2r hx hCoeffA.
have hB' := ler_wpM2r hy hCoeffB.
have hAlt :
    stepCoeff m * x +
      (pushCoeff m.+1 * y + pushCoeff m.+1 * y) + stepCoeff m.+1 * y
    <= cf * (x+y) by nra.
have hM' := ltW hMass.
rewrite eF ex ey -!EFinD lee_fin in hM'.
rewrite eF ex ey -?EFinM -?EFinD -?EFinM -?EFinD lee_fin.
apply: le_trans hAlt _.
have hTmp := ler_wpM2l (ltW hc1) hM'.
have eEta : cf * eta = e by rewrite mulrC /eta divfK ?gt_eqF.
have eRight : cf * (fval + eta) = cf * fval + e.
  by rewrite [cf * (fval + eta)]mulrDr eEta.
by rewrite eRight in hTmp.
Qed.
End NuDeformationCompactStepFlat.
