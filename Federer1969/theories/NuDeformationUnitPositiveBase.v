(** Federer (1969), 4.2.26, p. 431. Unit-scale
    decomposition, mass and support bounds in positive
    degree, on one common admissible translation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentSupportGeometry
  CurrentMassSealed NormalCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentInclusions LipschitzNeighbourhoodRetractUP
  BoundaryRectifiabilityLocalReplacement PolyhedralCurrentUnion
  CubicalSkeleton CubicalRetractionSymmetry EuclideanClosedSupportTube
  EuclideanLebesgueDimensions AdmissibleDeformationUP
  DeformationTheoremStatement
  DeformationTheoremDecomposition DeformationTheoremAdmissible
  DeformationTheoremWeight
  DeformationTheoremTranslation FlatChainsModNuCongruence
  FlatChainsModNuBoundaryApprox
  FlatChainsModNuMass FlatChainsModNuNormalMass ExtendedRealOrderLimit
  FlatCompactnessCorollary NuDeformationApproximationSupportPair
  NuDeformationApproximationSupportSequence NuDeformationPairedTranslation
  NuDeformationWeightedConvergenceCurrent NuDeformationTranslationVariation
  NuDeformationUnitIndex NuDeformationUnitPositiveLimits
  NuDeformationUnitMassLimit
  NuDeformationUnitMassPositive NuDeformationUnitSupportBounds
  NuDeformationTranslationIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitPositiveBase.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu j : nat.
Local Notation m := j.+1.
Hypothesis hj : (j < n)%N.
Hypothesis hNu : (0 < nu)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation CT p := (@current_space R h2 n Full hFull p).
Local Notation M p := (@CurrentMass.value R h2 n p Full hFull).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation Nnu p := (@nu_normal_mass R h2 n Full hFull nu p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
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
Local Notation approx p K := (@nu_deformation_shrinking_approximation R h2 n
  Full hFull nu p K).
Local Notation RLim p L :=
  (@nu_deformation_supported_rectifiable_limit R h2 n Full hFull nu p L).
Local Notation adm p a :=
  (@is_admissible_current R h2 n (@deformation_weight R n p a) p).
Local Notation push p a := (@deformation_push R h2 n p p a p).
Local Notation step p a := (@deformation_step R h2 n p p a p).
Local Notation chain p a := (@deformation_chain R h2 n p a p).
Variable K : Index.
Hypothesis hRet : @is_metric_lipschitz_neighbourhood_retract R XT Full (car K).
Variable T : CT m.
Hypothesis hT : IF m T.
Hypothesis hTK : forall x, spt m T x -> Int (car K) x.
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation Mu p U := (@nu_deformation_variation R h2 n nu p U).
Local Notation var p Y hY i :=
  (@deformation_variation R h2 n p (Y i)
    (integral_current_normal_supported (hY.1.1 i)).1.1.1).

Hypothesis hN : (Nnu m T < +oo)%E.

(** Source for [nu_deformation_positive_unit_base]:
    the common translation for Federer 4.2.26, p. 431,
    applied to the two support-constrained approximating
    sequences. The four limits give the unit-scale
    decomposition, mass bounds, and support bounds. *)
Theorem nu_deformation_positive_unit_base (N : set E) :
  Leb N = 0%E ->
  exists (CC L : Index) (Rs : nat -> CT m) (Qs : nat -> CT j)
      (a : E) (phi : nat -> nat) (P Q : CT m) (S : CT m.+1)
      (hR : approx m K T Rs) (hQ : approx j K (bd j T) Qs),
    (forall x, car K x -> Int (car CC) x) /\
    (forall x, tube (car CC) x -> Int (car L) x) /\
    ~ N a /\ @cubical_unit_cube R n a /\ (forall i, (i <= phi i)%N) /\
    (Mnu m T < +oo)%E /\ (Mnu j (bd j T) < +oo)%E /\
    (W (Mu m T) m a < +oo)%E /\ (W (Mu j (bd j T)) j a < +oo)%E /\
    extended_order_limit (fun i => W (var m Rs hR (phi i)) m a) (W (Mu m T) m
  a) /\
    extended_order_limit (fun i => W (var j Qs hQ (phi i)) j a)
      (W (Mu j (bd j T)) j a) /\
    (forall i, adm m a (Rs i)) /\ (forall i, adm j a (Qs i)) /\
    poly m P /\ spt m P `<=` @cubical_skeleton R n m /\
    spt j (bd j P) `<=` @cubical_skeleton R n j /\
    spt m P `<=` tube (car K) /\
    Cong m T (P + Q + bd m S) /\
    RLim m L P (fun i => push m a (Rs (phi i)) - step j a (Qs (phi i))) /\
    RLim j L (bd j P) (fun i => push j a (Qs (phi i))) /\
    RLim m L Q (fun i => chain j a (Qs (phi i))) /\
    RLim m.+1 L S (fun i => chain m a (Rs (phi i))) /\
    [ /\ (Mnu m P <= (gamma m)%:E * (Mnu m T + Mnu j (bd j T)))%E,
      (Mnu j (bd j P) <= (gamma m)%:E * Mnu j (bd j T))%E,
      (Mnu m Q <= (gamma m)%:E * Mnu j (bd j T))%E &
      (Mnu m.+1 S <= (gamma m)%:E * Mnu m T)%E ] /\
    (sptNu m P `|` sptNu m.+1 S `<=` tube (sptNu m T)) /\
    (sptNu j (bd j P) `|` sptNu m Q `<=` tube (sptNu j (bd j T))).
Proof.
move=> hNull.
have hM0 := @nu_mass_ge0 R h2 n Full hFull nu m T.
have hMB0 := @nu_mass_ge0 R h2 n Full hFull nu j (bd j T).
have hMT : (Mnu m T < +oo)%E := le_lt_trans (leeDl _ hMB0) hN.
have hMB : (Mnu j (bd j T) < +oo)%E := le_lt_trans (leeDr _ hM0) hN.
have [Rs [Qs [hR [hQ [hCross _]]]]] :=
  @nu_deformation_paired_support_approximating_sequences
    R h2 n Full hFull nu K hRet j T hT hTK.
have [CC [L [hKC hL]]] := @nu_deformation_unit_compact_indices R n K.
have [As [Bs [Cs [hAs [hBs [hCs [hAdj [hCor [a [phi Ha]]]]]]]]]] :=
  @nu_deformation_paired_good_translation R h2 n nu K j T Rs Qs hR.1 hQ.1
    N hj hT hTK hMT hMB hCross hNull.
have [hNa [ha [hOrd [hInc [hWR [hWB [hWFinR [hWFinB [hFW [hLR
  [hLB [hSumA [hSumB [hLimA hLimC]]]]]]]]]]]]]] := Ha.
have hPhi := flat_compactness_increasing_ge hInc.
have [P [Q [S [hPoly [hSk [hSkB [hActual [hDec [hP [hBP [hQ0 hS]]]]]]]]]]] :=
  @nu_deformation_unit_positive_limits R h2 n j nu hj hNu K CC L hKC hL
    T hT hTK hMT hMB Rs Bs Qs As Cs hR hQ hAs hBs hCs hAdj hCor a ha phi
    hPhi hOrd hWFinR hWFinB hLR hLB hSumA hSumB hLimA hLimC.
have hOrdR i : adm m a (Rs i).
  have hMem : Rs i \in [:: Rs i; Bs i; Rs i - Bs i] by rewrite inE eqxx.
  exact: ((hOrd i).1 _ hMem).2.2.
have hOrdQ i : adm j a (Qs i).
  have hMem : Qs i \in [:: Qs i; As i; Cs i; Cs i *+ nu;
      Qs i + As i; bd j (Rs i); bd j (Bs i); bd j (Rs i - Bs i)].
    by rewrite inE eqxx.
  exact: ((hOrd i).2 _ hMem).2.2.
pose hRepR i := (integral_current_normal_supported (hR.1.1 i)).1.1.1.
pose hRepQ i := (integral_current_normal_supported (hQ.1.1 i)).1.1.1.
have hBIF := @nu_global_boundary_integral_flat R h2 n Full hFull j T hT.
have hOrdML := @nu_deformation_ordinary_variations_total_limit R h2 n nu
  j K (bd j T) Qs hRepQ hBIF hQ.1 hMB.
have eQ : (fun i => @deformation_variation R h2 n j (Qs i) (hRepQ i) setT) =
    (fun i => M j (Qs i)).
  by apply: funext=> i; exact: deformation_variation_total.
rewrite eQ (@nu_deformation_variation_laws R h2 n nu j (bd j T) hBIF hMB).2.2
  in hOrdML.
have hML : extended_order_limit (fun i => M j (Qs (phi i))) (Mnu j (bd j T)).
  have [hLow hHigh] := hOrdML.
  split=> b hb.
    have [N0 h0] := hLow b hb.
    exists N0=> i hi; exact: h0 (phi i) (leq_trans hi (hPhi i)).
  have [N0 h0] := hHigh b hb.
  exists N0=> i hi; exact: h0 (phi i) (leq_trans hi (hPhi i)).
have hMass := @nu_deformation_positive_unit_mass R h2 n nu L j a T
  (fun i => Rs (phi i)) (fun i => Qs (phi i)) P Q S
  (fun i => hRepR (phi i)) (fun i => hRepQ (phi i)) hj ha
  (fun i => hOrdR (phi i)) (fun i => hOrdQ (phi i)) hP hBP hQ0 hS hT hMT hMB
  (fun i => (hFW i).1) (fun i => (hFW i).2) hWFinR hWFinB hWR hWB hLR hLB hML.
have [hSupp hSuppB] := @nu_deformation_positive_unit_support R h2 n nu j hj
  L a ha T P Q S (fun i => Rs (phi i)) (fun i => Qs (phi i)) phi hPhi hT
  (fun i => hOrdR (phi i)) (fun i => hOrdQ (phi i))
  (fun i => hR.2.1 (phi i)) (fun i => hQ.2.1 (phi i))
  hP hBP hQ0 hS.
exists CC, L, Rs, Qs, a, phi, P, Q, S, hR, hQ.
split; first exact hKC.
split; first exact hL.
split; first exact hNa.
split; first exact ha.
split; first exact hPhi.
split; first exact hMT.
split; first exact hMB.
split; first exact hWFinR.
split; first exact hWFinB.
split; first exact hLR.
split; first exact hLB.
split; first exact hOrdR.
split; first exact hOrdQ.
split; first exact hPoly.
split; first exact hSk.
split; first exact hSkB.
split; first exact hActual.
split; first exact hDec.
split; first exact hP.
split; first exact hBP.
split; first exact hQ0.
split; first exact hS.
split; first exact hMass.
exact: (conj hSupp hSuppB).
Qed.
End NuDeformationUnitPositiveBase.
