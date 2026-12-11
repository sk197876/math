(** Federer (1969), 4.2.26, p. 431. Construction of the
    two actual deformation limits in degree zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentSupportGeometry
  NormalCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  AdmissibleDeformationUP AdmissibleDeformationRectifiableIndex
  EuclideanClosedSupportTube CurrentCompactTubeIndex CubicalSkeleton
  CubicalRetraction
  CubicalRetractionSymmetry PolyhedralCurrentUnion FlatChainsModNuCongruence
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuBoundaryApprox
  ExtendedRealOrderLimit DeformationTheoremDecomposition
  DeformationTheoremClasses
  DeformationTheoremSupport DeformationTheoremAdmissible
  DeformationTheoremWeight
  DeformationTheoremTranslation NuDeformationApproximationSupportSequence
  NuDeformationTranslationIntegral NuDeformationTranslationVariation
  NuDeformationLimitFlat NuDeformationLimitAlgebra NuDeformationUnitCubicalLimit
  NuDeformationUnitImages NuDeformationUnitPrimary NuDeformationUnitTailAdapter
  NuDeformationUnitApproxLimit NuDeformationUnitMassLimit
  NuDeformationUnitSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitZeroLimits.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Variable nu : nat.
Hypothesis hNu : (0 < nu)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation r := ((2 * n%:R)%R : R).
Variables K CC L : Index.
Hypothesis hKC : forall x, car K x -> Int (car CC) x.
Hypothesis hL : forall x, tube (car CC) r x -> Int (car L) x.
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation sptNu p := (@nu_support R h2 n Full hFull nu p).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation IF p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation rectIn p :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull L).
Local Notation IFIn p :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p L).
Local Notation poly p := (@is_integral_polyhedral_current R h2 n p Full hFull).
Local Notation RLim p :=
  (@nu_deformation_supported_rectifiable_limit R h2 n Full hFull nu p L).
Local Notation Cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation Fnu p := (@nu_flat_size R h2 n Full hFull L nu p).
Local Notation q := (@nu_deformation_approximation_error R).
Local Notation W := (@nu_deformation_weighted_integral R n).
Variable T : C 0%N.
Hypothesis hT : IF 0%N T.
Hypothesis hTK : forall x, spt 0%N T x -> Int (car K) x.
Hypothesis hMT : (Mnu 0%N T < +oo)%E.
Variable Y : nat -> C 0%N.
Hypothesis hY : @nu_deformation_shrinking_approximation R h2 n Full hFull
  nu 0%N K T Y.
Local Notation hR i := (integral_current_normal_supported (hY.1.1 i)).1.1.1.
Local Notation var i := (@deformation_variation R h2 n 0%N (Y (i)%N) (hR
  (i)%N)).
Local Notation mu := (@nu_deformation_variation R h2 n nu 0%N T).
Variable a : E.
Hypothesis ha : @cubical_unit_cube R n a.
Local Notation u := (fun x : X => @cubical_retraction_weight R n 0%N (x + a)).
Local Notation v := (@deformation_weight R n 0%N a).
Hypothesis hAdm : forall i, @is_admissible_degree_current R h2 n u 0%N (Y i).
Hypothesis hW : (W mu 0%N a < +oo)%E.
Hypothesis hWLim : extended_order_limit (fun i => W (var i) 0%N a) (W mu 0%N a).
Local Notation Pord i := (@deformation_skeleton_part_zero R h2 n a (Y i)).
Local Notation Sord i := (@deformation_homotopy_part R h2 n 0%N a (Y i)).

(** Source for [nu_deformation_unit_zero_limits]:
    the degree-zero construction on Federer pp. 408 and 431,
    using the two compact limits and the exact modular
    decomposition, mass-ready sequences and support bounds. *)
Lemma nu_deformation_unit_zero_limits :
  exists (P : C 0%N) (S : C 1%N),
    poly 0%N P /\ spt 0%N P `<=` @cubical_skeleton R n 0%N /\
    spt 0%N P `<=` tube (car K) r /\
    Cong 0%N T (P + bd 0%N S) /\
    sptNu 0%N P `|` sptNu 1%N S `<=` tube (sptNu 0%N T) r /\
    RLim 0%N P (fun i => Pord i) /\ RLim 1%N S (fun i => Sord i).
Proof.
have hKsub : car K `<=` car CC.
  by move=> x hx; exact (@norm_domain_interior_member R X NX hNX
    (car CC) x (@hKC x hx)).
have hKL x : tube (car K) r x -> Int (car L) x.
  move=> hx; apply: hL.
  exact: (@euclidean_closed_support_tube_mono R n _ _ _ _ hKsub
    (lexx _) x hx).
have hr : 0 <= r by rewrite mulr_ge0 ?ler0n.
have hKLsub : car K `<=` car L.
  move=> x hx.
  apply: (@norm_domain_interior_member R X NX hNX (car L) x).
  exact: hKL x (@euclidean_closed_support_tube_includes R n (car K) r hr x hx).
have hNorm i : @is_admissible_current R h2 n v 0%N (Y i).
  exact: (@deformation_degree_admissible R h2 n 0%N 0%N a 0%N (Y i)
    hn (leqnn 0) (hAdm i)).
have hTail := @nu_deformation_approximants_small_tails R h2 n nu 0%N K
  T Y hY.1 hT hTK hMT a id leqnn hW hWLim.
have [hPC _ hSC] := @nu_deformation_unit_primary_cauchy R h2 n hn
  nu 0%N (leq0n _) a ha K CC L hKC hL Y hY.1.1 hY.1.2.1
  hNorm id leqnn hTail.
have hAll i := @nu_deformation_unit_images_rectifiable R h2 n hn
  0%N 0%N (leq0n _) (leqnn _) (leq0n _) a ha (Y i) (hNorm i) K L hKL
    (integral_current_is_rectifiable_supported (hY.1.1 i)).
have hPR i : rectIn 0%N (Pord i) by have [h _ _] := hAll i.
have hSR i : rectIn 1%N (Sord i) by have [_ _ h] := hAll i.
pose Out := @current_compact_closed_tube_index R n Full K r (fun _ _ => I).
have hPPoly i : poly 0%N (Pord i).
  have [_ _ _ h] := @deformation_classes_zero R h2 n hn a (Y i) ha (hAdm i).
  have hI : @is_integral_current R h2 n Full hFull 0%N (Y i)
    by exists K; exact: hY.1.1.
  exact: (h hI).1.
have hPI i : @is_integral_current R h2 n Full hFull 0%N (Pord i).
  exact: integral_polyhedral_current_is_integral (hPPoly i).
have hPS i : spt 0%N (Pord i) `<=` @cubical_skeleton R n 0%N.
  by have [_ h] := @deformation_support_zero R h2 n hn a (Y i) ha (hAdm i).
have hDisp i := @nu_deformation_unit_images_support R h2 n hn
  0%N 0%N (leq0n _) (leqnn _) (leq0n _) a ha (Y i) (hNorm i)
  (integral_current_normal_supported (hY.1.1 i)).1.2.
have hKOut i : spt 0%N (Pord i) `<=` car Out.
  move=> x hx; have [hI _ _] := hDisp i.
  have hJ := @rectifiable_current_support R h2 n 0%N Full hFull K (Y i)
    (integral_current_is_rectifiable_supported (hY.1.1 i)).
  exact: (@euclidean_closed_support_tube_mono R n _ _ _ _ hJ
    (lexx r) x (hI x hx)).
have hPF i := rectifiable_current_is_integral_flat_supported (hPR i).
have hSF i := rectifiable_current_is_integral_flat_supported (hSR i).
have hNoError : forall e : R, 0 < e -> exists N, forall i, (N <= i)%N ->
    (Fnu 0%N (Pord i - Pord i) < e%:E)%E.
  by move=> e he; exists 0%N=> i _; rewrite subrr nu_flat_size_zero lte_fin.
have [i [hP0 _]] := @nu_deformation_unit_cubical_representative
  R h2 n 0%N nu Out L hKL (fun i => Pord i) (fun i => Pord i)
  hNu hPI hKOut hPS (fun _ => I) hPF hPC hNoError.
have [S [hS hSL]] := @nu_deformation_flat_complete R h2 n Full hFull
  nu L 1%N (fun i => Sord i) hSF hSC.
have hYL := @nu_deformation_unit_approximant_limit R h2 n Full hFull
  K L hKLsub nu 0%N T Y hY.2.2.1 id leqnn.
have hSLB := @nu_deformation_flat_limit_boundary R h2 n Full hFull
  L nu 0%N S (fun i => Sord i) hSL.
have hDecL := @nu_deformation_flat_limit_add R h2 n Full hFull
  L nu 0%N (Pord i) (bd 0%N S) _ _ hP0 hSLB.
have eY : (fun i => Pord i + bd 0%N (Sord i)) = Y.
  apply: funext=> k.
  exact: esym (@deformation_decomposition_zero R h2 n hn a (Y k) (hAdm k)).
rewrite eY in hDecL.
have hDec : Cong 0%N T (Pord i + bd 0%N S).
  exists L; exact: (@nu_deformation_flat_limit_equal_size R h2 n Full hFull
    L nu 0%N T _ Y hYL hDecL).
have hCarryP k : spt 0%N (Pord k) `<=` tube (tube (sptNu 0%N T) (q k)) r.
  move=> x hx; have [hI _ _] := hDisp k.
  exact: (@euclidean_closed_support_tube_mono R n _ _ _ _ (hY.2.1 k)
    (lexx r) x (hI x hx)).
have hCarryS k : spt 1%N (Sord k) `<=` tube (tube (sptNu 0%N T) (q k)) r.
  move=> x hx; have [_ _ hI] := hDisp k.
  exact: (@euclidean_closed_support_tube_mono R n _ _ _ _ (hY.2.1 k)
    (lexx r) x (hI x hx)).
have hSP := @nu_deformation_primary_limit_support R h2 n nu 0%N 0%N L
  T (Pord i) (fun i => Pord i) id hT (hPF i) hPF hP0 leqnn hCarryP.
have hSS := @nu_deformation_primary_limit_support R h2 n nu 0%N 1%N L
  T S (fun i => Sord i) id hT hS hSF hSL leqnn hCarryS.
exists (Pord i), S; split; first exact: hPPoly.
split; first exact: hPS.
split; first exact: hKOut.
split=> //; split; first by move=> x [hx|hx]; [exact: hSP | exact: hSS].
by split; [exact: (conj (hPF i) (conj hPR hP0)) |
  exact: (conj hS (conj hSR hSL))].
Qed.
End NuDeformationUnitZeroLimits.
