(** Federer (1969), 4.2.26, p. 431. Unit-scale
    decomposition, mass and support bounds in degree
    zero and positive ambient dimension. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentSupportGeometry
  IntegralCurrentClassesUP IntegralCurrentInclusions
  LipschitzNeighbourhoodRetractUP BoundaryRectifiabilityLocalReplacement
  NormalCurrentsUP PolyhedralCurrentUnion
  CubicalSkeleton CubicalRetraction CubicalRetractionSymmetry
  EuclideanClosedSupportTube
  EuclideanLebesgueDimensions AdmissibleDeformationUP
  DeformationTheoremStatement
  DeformationTheoremDecomposition FlatChainsModNuCongruence FlatChainsModNuMass
  NuDeformationApproximationSupportPair
  NuDeformationApproximationSupportSequence
  NuDeformationUnitIndex NuDeformationUnitZeroLimits
  NuDeformationUnitZeroTranslation
  NuDeformationUnitMassLimit NuDeformationUnitMassZero
  NuDeformationTranslationIntegral NuDeformationTranslationVariation
  DeformationTheoremTranslation ExtendedRealOrderLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitZeroBase.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Variable nu : nat.
Hypothesis hNu : (0 < nu)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation bd := (@current_boundary R h2 n 0%N Full hFull).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation sptNu p := (@nu_support R h2 n Full hFull nu p).
Local Notation IF p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation poly p := (@is_integral_polyhedral_current R h2 n p Full hFull).
Local Notation Cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation Int := (norm_domain_interior NX).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation gamma := (@deformation_theorem_constant R n).
Local Notation tube A := (@euclidean_closed_support_tube R n A (2 * n%:R)).
Local Notation approx K := (@nu_deformation_shrinking_approximation R h2 n
  Full hFull nu 0%N K).
Local Notation RLim p L :=
  (@nu_deformation_supported_rectifiable_limit R h2 n Full hFull nu p L).
Local Notation adm a := (@is_admissible_degree_current R h2 n
  (fun x : X => @cubical_retraction_weight R n 0%N (x + a)) 0%N).
Variable K : Index.
Hypothesis hRet : @is_metric_lipschitz_neighbourhood_retract R XT Full (car K).
Variable T : C 0%N.
Hypothesis hT : IF 0%N T.
Hypothesis hTK : forall x, spt 0%N T x -> Int (car K) x.
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation Mu := (@nu_deformation_variation R h2 n nu 0%N T).
Local Notation var Y hY i :=
  (@deformation_variation R h2 n 0%N (Y i)
    (integral_current_normal_supported (hY.1.1 i)).1.1.1).

Hypothesis hM : (Mnu 0%N T < +oo)%E.

(** Source for [nu_deformation_zero_unit_base]:
    apply the degree-zero construction of Federer 4.2.9,
    p. 408 to the approximation of 4.2.26, p. 426,
    and pass to the limits for p. 431. *)
Theorem nu_deformation_zero_unit_base (N : set E) :
  Leb N = 0%E ->
  exists (CC L : Index) (Y : nat -> C 0%N) (a : E) (P : C 0%N) (S : C 1%N)
      (hY : approx K T Y),
    (forall x, car K x -> Int (car CC) x) /\
    (forall x, tube (car CC) x -> Int (car L) x) /\
    ~ N a /\ @cubical_unit_cube R n a /\
    (W Mu 0%N a < +oo)%E /\
    extended_order_limit (fun i => W (var Y hY i) 0%N a) (W Mu 0%N a) /\
    (forall i, adm a (Y i)) /\
    poly 0%N P /\ spt 0%N P `<=` @cubical_skeleton R n 0%N /\
    spt 0%N P `<=` tube (car K) /\
    Cong 0%N T (P + bd S) /\
    RLim 0%N L P (fun i => @deformation_skeleton_part_zero R h2 n a (Y i)) /\
    RLim 1%N L S (fun i => @deformation_homotopy_part R h2 n 0%N a (Y i)) /\
    (Mnu 0%N P <= Mnu 0%N T)%E /\
    (Mnu 1%N S <= (gamma 0%N)%:E * Mnu 0%N T)%E /\
    (sptNu 0%N P `|` sptNu 1%N S `<=` tube (sptNu 0%N T)).
Proof.
move=> hNull.
have [Y hY] := @nu_deformation_support_approximating_sequence
  R h2 n Full hFull nu 0%N K hRet T hT hTK.
have [CC [L [hKC hL]]] := @nu_deformation_unit_compact_indices R n K.
have [a [hNa [ha [hAdm [hW [hWL hML]]]]]] :=
  @nu_deformation_unit_zero_translation R h2 n K nu T hT hM Y hY.1 N hNull.
have [P [S [hP [hGrid [hActual [hEq [hSupport [hPL hSL]]]]]]]] :=
  @nu_deformation_unit_zero_limits R h2 n hn nu hNu K CC L hKC hL T
    hT hTK hM Y hY a ha hAdm hW hWL.
have [hMP hMS] := @nu_deformation_zero_unit_mass R h2 n nu L a T Y P S
  hn ha hAdm hPL hSL hML.
exists CC, L, Y, a, P, S, hY.
split; first exact hKC.
split; first exact hL.
split; first exact hNa.
split; first exact ha.
split; first exact hW.
split; first exact hWL.
split; first exact hAdm.
split; first exact hP.
split; first exact hGrid.
split; first exact hActual.
split; first exact hEq.
split; first exact hPL.
split; first exact hSL.
split; first exact hMP.
exact: (conj hMS hSupport).
Qed.
End NuDeformationUnitZeroBase.
