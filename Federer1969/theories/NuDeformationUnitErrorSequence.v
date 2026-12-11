(** Federer (1969), 4.2.26, p. 431. Vanishing weighted
    error sequences in the modular cubical decomposition. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentMassSealed
  IntegralCurrentClassesUP IntegralCurrentInclusions
  CubicalRetractionSymmetry EuclideanClosedSupportTube
  AdmissibleDeformationUP DeformationTheoremDecomposition
  DeformationTheoremAdmissible DeformationTheoremWeight DeformationTheoremMass
  DeformationTheoremTranslation FlatChainsModNuSize ExtendedRealOrderLimit
  RealScalarOrderLimits RealFiniteOrderLimitSum
  NuDeformationPairedTranslationOrdinary NuDeformationTranslationIntegral
  NuDeformationUnitAdjusted NuDeformationUnitErrors
  NuDeformationUnitMassBounds NuDeformationUnitMassLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitErrorSequence.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j nu : nat.
Hypothesis hj : (j < n)%N.
(** Source for [hnUnitErrorSequence]: Federer 4.2.26, p. 431,
    positive input degree forces positive ambient dimension. *)
Let hnUnitErrorSequence : (0 < n)%N := leq_trans (ltn0Sn j) hj.
(** Source for [hjUnitErrorSequence]: Federer 4.2.26, p. 431,
    the boundary degree is at most the ambient dimension. *)
Let hjUnitErrorSequence : (j <= n)%N := ltnW hj.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variables K L : smooth_compact_set hNX Full.
Hypothesis hL : forall x,
  @euclidean_closed_support_tube R n (smooth_compact_carrier K) (2 * n%:R) x ->
  norm_domain_interior NX (smooth_compact_carrier L) x.
Variable a : X.
Hypothesis ha : @cubical_unit_cube R n a.
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation M p := (@CurrentMass.value R h2 n p Full hFull).
Local Notation push p := (@deformation_push R h2 n p p a p).
Local Notation step p := (@deformation_step R h2 n p p a p).
Local Notation chain p := (@deformation_chain R h2 n p a p).
Local Notation intIn p :=
  (@is_integral_current_supported_in R h2 n Full hFull p K).
Local Notation Fnu p := (@nu_flat_size R h2 n Full hFull L nu p).
Local Notation weight p := (@deformation_weight R n p a).
Local Notation adm p := (@is_admissible_current R h2 n (weight p) p).
Local Notation W := (@nu_deformation_weighted_integral R n).
Variables Rs Bs : nat -> C m.
Variables Qs As Cs : nat -> C j.
Hypothesis hAs : forall i, intIn j (As i).
Hypothesis hBs : forall i, intIn m (Bs i).
Hypothesis hCs : forall i, intIn j (Cs i).
Hypothesis hOrd :
  @nu_deformation_paired_ordinary_admissibility R h2 n j nu Rs Bs Qs As Cs a.
Hypothesis hBd : forall i, bd j (Rs i - Bs i) = Qs i + As i + Cs i *+ nu.
Local Notation hRA i := (integral_current_normal_supported (hAs i)).1.1.1.
Local Notation hRB i := (integral_current_normal_supported (hBs i)).1.1.1.
Local Notation rhoA i := (@deformation_variation R h2 n j (As i) (hRA i)).
Local Notation rhoB i := (@deformation_variation R h2 n m (Bs i) (hRB i)).
Local Notation costA i := (W (rhoA i) j a).
Local Notation costB i := (W (rhoB i) m a).
Variable phi : nat -> nat.
Hypotheses (hFA : forall i, (costA (phi i) < +oo)%E)
  (hFB : forall i, (costB (phi i) < +oo)%E)
  (hLA : extended_order_limit (fun i => costA (phi i)) 0%E)
  (hLB : extended_order_limit (fun i => costB (phi i)) 0%E).
Local Notation pOrd := (@deformation_skeleton_part R h2 n j a).
Local Notation qOrd := (@deformation_boundary_part R h2 n j a).
Local Notation sOrd := (@deformation_homotopy_part R h2 n m a).
Local Notation Adj i := (Rs (phi i) - Bs (phi i)).
Local Notation close p Y Z := (forall e : R, 0 < e -> exists N,
  forall i, (N <= i)%N -> (Fnu p (Y i - Z i)%R < e%:E)%E).
Local Notation nPow p := (((n%:R : R) ^+ p)%R).
(** Source for [chainCoeff]: Federer 4.2.26, p. 431,
    the homotopy estimate sums the bounds for its individual steps. *)
Let chainCoeff (p : nat) : R := (n.+1 - p)%:R * nPow p.+1.

(** Source for [nu_deformation_unit_corrected_coherence]:
    in the construction of 4.2.26, p. 431, the corrections
    have weighted mass tending to zero. Consequently the
    primary sequences and the actual ordinary deformation
    parts give the same modular flat limits. *)
Lemma nu_deformation_unit_corrected_coherence :
  [ /\ close m (fun i => push m (Rs (phi i)) - step j (Qs (phi i)))
      (fun i => pOrd (Adj i)),
    close j (fun i => bd j (pOrd (Adj i))) (fun i => push j (Qs (phi i))),
    close m (fun i => chain j (Qs (phi i))) (fun i => qOrd (Adj i)) &
    close m.+1 (fun i => chain m (Rs (phi i))) (fun i => sOrd (Adj i)) ].
Proof.
have hErrors i :
    [ /\ (Fnu m ((push m (Rs (phi i)) - step j (Qs (phi i))) -
          pOrd (Adj i))%R <= (nPow m)%:E * costA (phi i) + (nPow m)%:E *
  costB (phi i))%E,
      (Fnu j (bd j (pOrd (Adj i)) - push j (Qs (phi i)))%R <=
          (nPow j)%:E * costA (phi i))%E,
      (Fnu m (chain j (Qs (phi i)) - qOrd (Adj i))%R <=
          (chainCoeff j)%:E * costA (phi i))%E &
      (Fnu m.+1 (chain m (Rs (phi i)) - sOrd (Adj i))%R <=
          (chainCoeff m)%:E * costB (phi i))%E ].
  pose k := phi i.
  have hRefK : Rs k \in [:: Rs k; Bs k; Rs k - Bs k] by rewrite inE eqxx.
  have hCorrK : Bs k \in [:: Rs k; Bs k; Rs k - Bs k] by rewrite !inE eqxx
  !orbT.
  have hAdjK : Rs k - Bs k \in [:: Rs k; Bs k; Rs k - Bs k].
    by rewrite !inE eqxx !orbT.
  have hBoundK : Qs k \in [:: Qs k; As k; Cs k; Cs k *+ nu; Qs k + As k;
      bd j (Rs k); bd j (Bs k); bd j (Rs k - Bs k)] by rewrite inE eqxx.
  have hErrK : As k \in [:: Qs k; As k; Cs k; Cs k *+ nu; Qs k + As k;
      bd j (Rs k); bd j (Bs k); bd j (Rs k - Bs k)] by rewrite !inE eqxx !orbT.
  have hPairK : Qs k + As k \in [:: Qs k; As k; Cs k; Cs k *+ nu; Qs k + As k;
      bd j (Rs k); bd j (Bs k); bd j (Rs k - Bs k)] by rewrite !inE eqxx !orbT.
  have hMultK : Cs k \in [:: Qs k; As k; Cs k; Cs k *+ nu; Qs k + As k;
      bd j (Rs k); bd j (Bs k); bd j (Rs k - Bs k)] by rewrite !inE eqxx !orbT.
  have hBdK : bd j (Rs k - Bs k) \in
    [:: Qs k; As k; Cs k; Cs k *+ nu; Qs k + As k;
      bd j (Rs k); bd j (Bs k); bd j (Rs k - Bs k)] by rewrite !inE eqxx !orbT.
  have [hTop hLower] := hOrd k.
  have hAdj := (hTop _ hAdjK).1.
  have hBdAd := (hLower _ hBdK).1.
  have hCorr := (hTop _ hCorrK).2.2.
  have hErr := (hLower _ hErrK).2.2.
  have [hE1 hE2 hE3 hE4] := @nu_deformation_unit_corrected_errors
    R h2 n j nu hj K L hL a ha (Rs k) (Bs k) (Qs k) (As k) (Cs k)
      (hBd k) hAdj hBdAd (hTop _ hRefK).2.2 hCorr
      (hLower _ hBoundK).2.2 hErr (hLower _ hPairK).2.2 (hLower _ hMultK).2.2
      (integral_current_is_rectifiable_supported (hBs k))
      (integral_current_is_rectifiable_supported (hAs k))
      (integral_current_is_rectifiable_supported (hCs k)).
  have hCA := @nu_deformation_primary_weight_bound R h2 n j a (As k) (hRA k)
  (hFA i).
  have hCB := @nu_deformation_primary_weight_bound R h2 n m a (Bs k) (hRB k)
  (hFB i).
  have hCA0 : (0 <= costA k)%E.
    have [hm hr] := deformation_variation_laws (hRA k).
    exact: (@nu_deformation_weighted_integral_laws R n _ j a hm hr).2.
  have hCB0 : (0 <= costB k)%E.
    have [hm hr] := deformation_variation_laws (hRB k).
    exact: (@nu_deformation_weighted_integral_laws R n _ m a hm hr).2.
  have hCAn : costA k \is a fin_num.
    by rewrite (ge0_fin_numE hCA0); exact: hFA i.
  have hCBn : costB k \is a fin_num.
    by rewrite (ge0_fin_numE hCB0); exact: hFB i.
  rewrite -(fineK hCAn) in hCA.
  rewrite -(fineK hCBn) in hCB.
  have hP_C := @deformation_push_mass_le R h2 n hnUnitErrorSequence m m a m
  (Bs k) (hRB k)
    (fine (costB k)) hj (leqnn m) (leqW hj) hCorr hCB.
  have hP_A := @deformation_push_mass_le R h2 n hnUnitErrorSequence j j a j
  (As k) (hRA k)
    (fine (costA k)) hjUnitErrorSequence (leqnn j) (leqW hjUnitErrorSequence)
  hErr hCA.
  have hSt_A := @deformation_step_mass_le R h2 n hnUnitErrorSequence j j a j
  (As k) (hRA k)
    (fine (costA k)) hjUnitErrorSequence (leqnn j) hjUnitErrorSequence ha
  hErr hCA.
  have hChA := @deformation_chain_mass_le R h2 n hnUnitErrorSequence j a j
  (As k) (hRA k)
    (fine (costA k)) hjUnitErrorSequence ha hErr hCA.
  have hChB := @deformation_chain_mass_le R h2 n hnUnitErrorSequence m a m
  (Bs k) (hRB k)
    (fine (costB k)) hj ha hCorr hCB.
  rewrite EFinM (fineK hCBn) in hP_C.
  rewrite EFinM (fineK hCAn) in hP_A.
  rewrite EFinM (fineK hCAn) in hSt_A.
  split.
  - have hSum := leeD hP_C hSt_A.
    rewrite (addeC ((nPow m)%:E * costB k)%E ((nPow m)%:E * costA k)%E) in hSum.
    exact: le_trans hE1 hSum.
  - exact: le_trans hE2 hP_A.
  - apply: le_trans hE3 _.
    by rewrite -(fineK hCAn) -EFinM /chainCoeff -mulrA.
  apply: le_trans hE4 _.
  by rewrite -(fineK hCBn) -EFinM /chainCoeff -mulrA.
have hFAn i : costA (phi i) \is a fin_num.
  have [hm hr] := deformation_variation_laws (hRA (phi i)).
  by rewrite (ge0_fin_numE (@nu_deformation_weighted_integral_laws R n _ j a
  hm hr).2); exact: hFA i.
have hFBn i : costB (phi i) \is a fin_num.
  have [hm hr] := deformation_variation_laws (hRB (phi i)).
  by rewrite (ge0_fin_numE (@nu_deformation_weighted_integral_laws R n _ m a
  hm hr).2); exact: hFB i.
have hLin c d : extended_order_limit
    (fun i => (c%:E * costA (phi i) + d%:E * costB (phi i))%E) 0%E.
  have eA : (fun i => costA (phi i)) = (fun i => (fine (costA (phi i)))%:E).
    by apply: funext=> i; exact: esym (fineK (hFAn i)).
  have eB : (fun i => costB (phi i)) = (fun i => (fine (costB (phi i)))%:E).
    by apply: funext=> i; exact: esym (fineK (hFBn i)).
  have hA' := hLA; have hB' := hLB.
  rewrite eA in hA'; rewrite eB in hB'.
  have h := real_finite_order_limit_sum (real_scalar_order_limit c hA')
    (real_scalar_order_limit d hB').
  have eSeq : (fun i => (c%:E * costA (phi i) + d%:E * costB (phi i))%E) =
    (fun i => (c * fine (costA (phi i)) + d * fine (costB (phi i)))%:E).
    by apply: funext=> i; rewrite !EFinD !EFinM !fineK.
  by rewrite eSeq; rewrite !mulr0 add0r in h.
have hLeft c : extended_order_limit (fun i => (c%:E * costA (phi i))%E) 0%E.
  have e : (fun i => (c%:E * costA (phi i) + 0%:E * costB (phi i))%E) =
      (fun i => (c%:E * costA (phi i))%E).
    by apply: funext=> i; rewrite mul0e adde0.
  by have h := hLin c 0; rewrite e in h.
have hRight d : extended_order_limit (fun i => (d%:E * costB (phi i))%E) 0%E.
  have e : (fun i => (0%:E * costA (phi i) + d%:E * costB (phi i))%E) =
      (fun i => (d%:E * costB (phi i))%E).
    by apply: funext=> i; rewrite mul0e add0e.
  by have h := hLin 0 d; rewrite e in h.
split.
- apply: (@nu_deformation_error_limit R h2 n Full hFull L nu m _ _ _
    _ (hLin (nPow m) (nPow m))).
  by move=> i; have [h _ _ _] := hErrors i.
- apply: (@nu_deformation_error_limit R h2 n Full hFull L nu j _ _
    (fun i => ((nPow j)%:E * costA (phi i))%E)); last exact: hLeft.
  by move=> i; have [_ h _ _] := hErrors i.
- apply: (@nu_deformation_error_limit R h2 n Full hFull L nu m _ _
    (fun i => ((chainCoeff j)%:E * costA (phi i))%E)); last exact: hLeft.
  by move=> i; have [_ _ h _] := hErrors i.
apply: (@nu_deformation_error_limit R h2 n Full hFull L nu m.+1 _ _
  (fun i => ((chainCoeff m)%:E * costB (phi i))%E)); last exact: hRight.
by move=> i; have [_ _ _ h] := hErrors i.
Qed.
End NuDeformationUnitErrorSequence.
