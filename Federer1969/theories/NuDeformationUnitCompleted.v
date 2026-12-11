(** Federer (1969), 4.2.26, p. 431. All fields of the
    modular deformation at unit scale, including the
    preserved rectifiable and polyhedral classes. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentSupportGeometry
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentMonotone
  RectifiableCurrentApproximationUP PolyhedralCurrentUnion
  CubicalSkeleton EuclideanLebesgueDimensions MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationUP DeformationTheoremAdmissible
  DeformationTheoremDecomposition
  FlatChainsModNuCongruence FlatChainsModNuMass FlatChainsModNuNormalMass
  NuDeformationStatement NuDeformationRescaleGeometry
  NuDeformationUnitClasses NuDeformationUnitCommonRetract
  NuDeformationUnitLiftSetup
  NuDeformationUnitLiftIndex NuDeformationUnitPositiveBase
  NuDeformationUnitZeroBase
  NuDeformationUnitClassTransfer.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitCompleted.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable nu : nat.
Hypothesis hNu : (0 < nu)%N.
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation IF p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation Nnu p := (@nu_normal_mass R h2 n Full hFull nu p).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Local Notation RectIn p K :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K).
Local Notation IntIn p K :=
  (@is_integral_current_supported_in R h2 n Full hFull p K).

(** Source for [nu_deformation_positive_unit]:
    the positive-degree deformation of Federer 4.2.26,
    p. 431, at unit scale. Fix the two possible lifts in
    each input degree before choosing the translation. *)
Theorem nu_deformation_positive_unit j (T : C j.+1) :
  (j < n)%N -> IF j.+1 T -> (Nnu j.+1 T < +oo)%E ->
  exists (P Q : C j.+1) (S : C j.+2),
    @nu_deformation_positive_conclusions R h2 n nu j 1 T P Q S.
Proof.
move=> hj hT hN.
have hn : (0 < n)%N := leq_trans (ltn0Sn j) hj.
have hj' := ltnW hj.
have [JT [UT [VT [hRT [hRVT [NT [hUT [hVT [hPolyT [hEqUT [hEqVT [hNT
  hEvtT]]]]]]]]]]]] :=
  @nu_deformation_class_lift_setup R h2 n nu j.+1 T hn hj.
have [JB [UB [VB [hRB [hRVB [NB [hUB [hVB [hPolyB [hEqUB [hEqVB [hNB
  hEvtB]]]]]]]]]]]] :=
  @nu_deformation_class_lift_setup R h2 n nu j (bd j T) hn hj'.
have [K [hRet [hTK [hKT hKB]]]] :=
  @nu_deformation_unit_common_retract R h2 n j.+1 T JT JB hT.
have hBTK x : spt j (bd j T) x -> Int (car K) x.
  move=> hx; apply: hTK; exact: current_boundary_support_subset hx.
have hBIF := @nu_global_boundary_integral_flat R h2 n Full hFull j T hT.
have hNull := @measure_null_union R E Leb (euclidean_lebesgue_is_measure R n)
  NT NB hNT hNB.
have [CC [L [Rs [Qs [a [phi [P [Q [S [hR [hQ hAll]]]]]]]]]]] :=
  @nu_deformation_positive_unit_base R h2 n nu j hj hNu K hRet T hT hTK hN
    (NT `|` NB) hNull.
have [hKC [hLC [hAvoid [ha [hPhi [hMT [hMB [hWFT [hWFB
    [hWLT [hWLB [hAdR [hAdQ hAll']]]]]]]]]]]]] := hAll.
have [hPolyP [hPS [hPBS [_ [hDec [hPL [hPBL [hQL [hSL [hMass [hSupport
  hSupportB]]]]]]]]]]] := hAll'.
have [hWUT [hWVT hSafeVT]] := hEvtT a ha (fun h => hAvoid (or_introl h)).
have [hWUB [hWVB hSafeVB]] := hEvtB a ha (fun h => hAvoid (or_intror h)).
have hRuT : RectIn j.+1 K UT :=
  @rectifiable_current_compact_monotone R h2 n Full hFull JT K hKT j.+1 UT hUT.
have hIVT : IntIn j.+1 K VT :=
  @integral_current_compact_monotone R h2 n Full hFull JT K hKT j.+1 VT hVT.
have hRuB : RectIn j K UB :=
  @rectifiable_current_compact_monotone R h2 n Full hFull JB K hKB j UB hUB.
have hIVB : IntIn j K VB :=
  @integral_current_compact_monotone R h2 n Full hFull JB K hKB j VB hVB.
have [hRectS hPolyS] := @nu_deformation_unit_chain_classes R h2 n hn nu
  j.+1 hj K CC L hKC hLC T hT hTK hMT Rs hR a ha phi hPhi hAdR hWFT hWLT
  S hSL UT VT hRT hRVT hRuT hIVT hPolyT hWUT hWVT hSafeVT
  (fun h => @nu_deformation_zero_size_enlarge R h2 n nu j.+1 T UT JT K hKT
  (hEqUT h))
  (fun h => @nu_deformation_zero_size_enlarge R h2 n nu j.+1 T VT JT K hKT
  (hEqVT h)).
have [hRectQ hPolyQ] := @nu_deformation_unit_chain_classes R h2 n hn nu
  j hj' K CC L hKC hLC (bd j T) hBIF hBTK hMB Qs hQ a ha phi hPhi hAdQ hWFB hWLB
  Q hQL UB VB hRB hRVB hRuB hIVB hPolyB hWUB hWVB hSafeVB
  (fun h => @nu_deformation_zero_size_enlarge R h2 n nu j (bd j T) UB JB K
  hKB (hEqUB h))
  (fun h => @nu_deformation_zero_size_enlarge R h2 n nu j (bd j T) VB JB K
  hKB (hEqVB h)).
have [hInt hIntB] :=
  @nu_deformation_positive_unit_integral_classes R h2 n nu j T P Q S
    hPolyP hDec hRectQ hRectS.
have hQF : IF j.+1 Q by exists L; exact hQL.1.
have hSF : IF j.+2 S by exists L; exact hSL.1.
exists P, Q, S; constructor.
- by split.
- by rewrite !expr1n invr1 !mule1.
- by rewrite mulr1; split.
- by rewrite !nu_deformation_unit_skeleton; split.
- exact hInt.
- exact hIntB.
- exact hPolyQ.
exact hPolyS.
Qed.

(** Source for [nu_deformation_zero_unit]:
    the degree-zero deformation of Federer 4.2.26,
    p. 431 and 4.2.9, p. 408, at unit scale. *)
Theorem nu_deformation_zero_unit (T : C 0%N) :
  (0 < n)%N -> IF 0%N T -> (Mnu 0%N T < +oo)%E ->
  exists (P : C 0%N) (S : C 1%N),
    @nu_deformation_zero_conclusions R h2 n nu 1 T P S.
Proof.
move=> hn hT hM.
have [JT [UT [VT [hRT [hRVT [NT [hUT [hVT [hPolyT [hEqUT [hEqVT [hNT
  hEvtT]]]]]]]]]]]] :=
  @nu_deformation_class_lift_setup R h2 n nu 0%N T hn (leq0n _).
have [K [hRet [hTK [hKT _]]]] :=
  @nu_deformation_unit_common_retract R h2 n 0%N T JT JT hT.
have [CC [L [Y [a [P [S [hY hAll]]]]]]] :=
  @nu_deformation_zero_unit_base R h2 n hn nu hNu K hRet T hT hTK hM NT hNT.
have [hKC [hLC [hAvoid [ha [hWF [hWL [hAd [hPolyP [hPS [_ [hDec [hPL [hSL
  [hMP [hMS hSupport]]]]]]]]]]]]]]] := hAll.
have [hWUT [hWVT hSafeVT]] := hEvtT a ha hAvoid.
have hRuT : RectIn 0%N K UT :=
  @rectifiable_current_compact_monotone R h2 n Full hFull JT K hKT 0%N UT hUT.
have hIVT : IntIn 0%N K VT :=
  @integral_current_compact_monotone R h2 n Full hFull JT K hKT 0%N VT hVT.
have hOrd k := @deformation_degree_admissible R h2 n 0%N 0%N a 0%N (Y k)
  hn (leqnn 0) (hAd k).
have [hRectS hPolyS] := @nu_deformation_unit_chain_classes R h2 n hn nu
  0%N (leq0n _) K CC L hKC hLC T hT hTK hM Y hY a ha id leqnn hOrd hWF hWL
  S hSL UT VT hRT hRVT hRuT hIVT hPolyT hWUT hWVT hSafeVT
  (fun h => @nu_deformation_zero_size_enlarge R h2 n nu 0%N T UT JT K hKT
  (hEqUT h))
  (fun h => @nu_deformation_zero_size_enlarge R h2 n nu 0%N T VT JT K hKT
  (hEqVT h)).
have hInt := @nu_deformation_zero_unit_integral_class R h2 n nu T P S
  hPolyP hDec hRectS.
have hSF : IF 1%N S by exists L; exact hSL.1.
exists P, S; constructor.
- by split.
- by rewrite invr1 !mule1; split.
- by rewrite mulr1.
- by rewrite nu_deformation_unit_skeleton.
- exact hInt.
exact hPolyS.
Qed.
End NuDeformationUnitCompleted.
