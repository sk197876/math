(** Federer (1969), 4.2.26, p. 431. The affine
    homotopy limits preserve the rectifiable and
    polyhedral classes of the input. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra CurrentSupportGeometry
  CurrentIntegrationCriterion IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentApproximationUP PolyhedralCurrentUnion
  CubicalRetraction CubicalRetractionSymmetry EuclideanClosedSupportTube
  NormalCurrentsUP AdmissibleDeformationUP DeformationTheoremDecomposition
  DeformationTheoremAdmissible DeformationTheoremWeight
  DeformationTheoremCompact
  DeformationTheoremTranslation FlatChainsModNuCongruence FlatChainsModNuMass
  FlatChainsModNuPolyhedral FlatChainsModNuSize ExtendedRealOrderLimit
  NuDeformationStatement NuDeformationClasses NuDeformationTranslationIntegral
  NuDeformationTranslationVariation NuDeformationApproximationSupportSequence
  NuDeformationUnitPolyhedralChain NuDeformationUnitTailAdapter
  NuDeformationUnitMassLimit
  NuDeformationLimitAlgebra NuDeformationLiftApproximation
  NuDeformationLiftStepCompatibility NuDeformationLiftChainLimit
  NuDeformationRectifiableImageChain NuDeformationLimitFlat.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitClassTransfer.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variables nu p : nat.
Hypothesis hp : (p <= n)%N.
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Variables K CC L : Index.
Hypothesis hKC : forall x, car K x -> Int (car CC) x.
Hypothesis hL : forall x, @euclidean_closed_support_tube R n (car CC) (2 *
  n%:R) x ->
  Int (car L) x.
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation spt m := (@current_support R h2 n Full hFull m).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu p).
Local Notation IF m := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n p Full
  hFull).
Local Notation Rectin m J :=
  (@is_rectifiable_current_supported_in R h2 n m Full hFull J).
Local Notation Intin :=
  (@is_integral_current_supported_in R h2 n Full hFull p K).
Local Notation lim m :=
  (@nu_deformation_flat_limit R h2 n Full hFull nu L m).
Local Notation RLim m :=
  (@nu_deformation_supported_rectifiable_limit R h2 n Full hFull nu m L).
Local Notation Fnu J m := (@nu_flat_size R h2 n Full hFull J nu m).
Local Notation rectMod m := (@nu_deformation_in_class R h2 n nu m
  (@nu_rect_classes R h2 n Full hFull nu m)).
Local Notation polyMod m := (@nu_deformation_in_class R h2 n nu m
  (@nu_polyhedral_classes R h2 n Full hFull nu m)).
Local Notation Poly := (@is_integral_polyhedral_current R h2 n p Full hFull).
Local Notation Cong m := (@nu_congruent R h2 n Full hFull nu m).
Local Notation massBase := (@CurrentMass.value R h2 n p Full hFull).
Local Notation W := (@nu_deformation_weighted_integral R n).
Variable T : C p.
Hypothesis hT : IF p T.
Hypothesis hTK : forall x, spt p T x -> Int (car K) x.
Hypothesis hM : (Mnu T < +oo)%E.
Variable Y : nat -> C p.
Hypothesis hY : @nu_deformation_shrinking_approximation R h2 n Full hFull
  nu p K T Y.
Local Notation hR i := (integral_current_normal_supported (hY.1.1 i)).1.1.1.
Local Notation rho i := (@deformation_variation R h2 n p (Y (i)%N) (hR (i)%N)).
Local Notation mu := (@nu_deformation_variation R h2 n nu p T).
Variable a : E.
Hypothesis ha : @cubical_unit_cube R n a.
Local Notation v := (@deformation_weight R n p a).
Local Notation hv := (@deformation_weight_admissible R n p a).
Local Notation u x := (@cubical_retraction_weight R n p (x + a)).
Local Notation g i := (@deformation_map R n i a).
Local Notation chain := (@deformation_chain R h2 n p a p).
Local Notation step i := (@deformation_step R h2 n p i a p).
Local Notation adm := (@is_admissible_current R h2 n v p).
Variable phi : nat -> nat.
Hypothesis hPhi : forall i, (i <= phi i)%N.
Hypothesis hOrd : forall i, adm (Y i).
Hypothesis hW : (W mu p a < +oo)%E.
Hypothesis hWlim : extended_order_limit (fun i => W (rho (phi i)) p a) (W mu
  p a).
Variable S : C p.+1.
Hypothesis hSL : RLim p.+1 S (fun i => chain (Y (phi i))).
Local Notation q := (@nu_deformation_approximation_error R).

(** Source for [nu_deformation_lift_mass_error]:
    the geometric mass approximants on Federer
    pp. 426–427 have ordinary mass error tending to
    zero, used for the lift on p. 431. *)
Local Lemma nu_deformation_lift_mass_error (U : C p) (Z : nat -> C p) :
  (forall i, (massBase (Z i - U) <= (q i)%:E)%E) ->
  forall e : R, 0 < e -> exists N, forall i, (N <= i)%N ->
    (massBase (Z i - U) < e%:E)%E.
Proof.
move=> hZ e he.
have [N hN] := @nu_deformation_approximation_error_small R e he.
exists N=> i hi.
apply: le_lt_trans (hZ i) _.
by rewrite lte_fin; exact: hN.
Qed.

(** Source for [nu_deformation_unit_chain_classes]:
    the two class implications for a homotopy part in
    Federer 4.2.26, p. 431. A rectifiable lift is
    approximated in ordinary mass, and an integral
    polyhedral lift is used as a constant sequence. *)
Lemma nu_deformation_unit_chain_classes (U V : C p) (hU : Rep U) (hV : Rep V) :
  Rectin p K U -> Intin V -> Poly V ->
  (W (deformation_variation hU) p a < +oo)%E ->
  (W (deformation_variation hV) p a < +oo)%E ->
  (forall x, spt p V x -> 0 < u x) ->
  (rectMod p T -> Fnu K p (T - U) = 0%E) ->
  (polyMod p T -> Fnu K p (T - V) = 0%E) ->
  (rectMod p T -> rectMod p.+1 S) /\ (polyMod p T -> polyMod p.+1 S).
Proof.
move=> hUR hVI hVP hWU hWV hSafe hEU hEV.
have hTail := @nu_deformation_approximants_small_tails R h2 n nu p K T Y
  hY.1 hT hTK hM a phi hPhi hW hWlim.
have hSF : IF p.+1 S by exists L; exact hSL.1.
have hComparison X0 (hX : Rep X0) (Z : nat -> C p) :
    Rectin p K X0 -> (W (deformation_variation hX) p a < +oo)%E ->
    Fnu K p (T - X0) = 0%E -> (forall i, Intin (Z i)) ->
    (forall i, (massBase (Z i - X0) <= (q i)%:E)%E) ->
    forall i (hpi : (p <= i)%N) (hi : (i <= n)%N),
    let f := @deformation_map_admissible R n p i a hn hp hpi (leqW hi) in
    let g0 := @deformation_map_admissible R n p i.+1 a hn hp (leqW hpi) hi in
    let Q := @nu_admissible_rectifiable_deformation_chain
      R h2 n n p v hv (g i) (g i.+1) f g0 X0 hX in
    Rectin p.+1 L Q /\ lim p.+1 Q (fun k => step i (Y (phi k))).
  move=> hRX hWX hEX hZI hZM i hpi hi /=.
  have hCross : exists b : R, forall N,
      (\sum_(i < N) Fnu K p (Y i - Z i) <= b%:E)%E.
    exists 1.
    exact: (@nu_deformation_lift_paired_flat_sum R h2 n Full hFull nu p K
      T X0 Y Z hEX hRX hZI hY.2.2.1 hZM).
  exact: (@nu_deformation_rectifiable_lift_step_flat_limit R h2 n hn nu p i
    hp hpi hi a ha K CC L hKC hL X0 hX Y Z hY.1.1 hZI hY.1.2.1 hCross
    hOrd phi hPhi hTail (nu_deformation_lift_mass_error hZM) hRX hWX).
have hEq R0 : lim p.+1 R0 (fun i => chain (Y (phi i))) -> Cong p.+1 S R0.
  move=> hR0; exists L.
  exact: (@nu_deformation_flat_limit_equal_size R h2 n Full hFull L nu p.+1
    S R0 (fun i => chain (Y (phi i))) hSL.2.2 hR0).
split.
- move=> hRT.
  have [Z [hZI hZM]] := @nu_deformation_rectifiable_lift_approximants
    R h2 n Full hFull p K U hUR.
  have hStep i : exists Q : C p.+1, (p <= i)%N -> (i <= n)%N ->
      Rectin p.+1 L Q /\ lim p.+1 Q (fun k => step i (Y (phi k))).
    have [hpi|hip] := leqP p i; last by exists 0.
    have [hi|hni] := leqP i n; last by exists 0; move=> _ hfalse.
    have h := @hComparison U hU Z hUR hWU (hEU hRT) hZI
      (fun i => ltW (hZM i)) i hpi hi.
    by eexists; move=> _ _; exact h.
  have [H hH] := choice hStep.
  have [hRect hLim] := @nu_deformation_lift_chain_flat_limit
    R h2 n nu p L a (fun k => Y (phi k)) H hH.
  apply: (@nu_deformation_rect_class_lift R h2 n nu p.+1 S).2.
  split=> //.
  exists (\sum_(p <= i < n.+1) H i); split; last exact: hEq.
  by exists L.
move=> hPT.
have hVR := integral_current_is_rectifiable_supported hVI.
have hNV := (integral_current_normal_supported hVI).1.
have hAdV := @deformation_support_admissible_weight R h2 n p a p V
  hn hNV hSafe.
have hErr i : (massBase (V - V) <= (q i)%:E)%E.
  by rewrite subrr current_mass_zero lee_fin; exact: ltW
  (@nu_deformation_approximation_error_positive R i).
have hStep i (hpi : (p <= i)%N) (hi : (i <= n)%N) :
    Rectin p.+1 L (step i V) /\ lim p.+1 (step i V) (fun k => step i (Y (phi
  k))).
  have h := @hComparison V hV (fun _ => V) hVR hWV (hEV hPT)
    (fun _ => hVI) hErr i hpi hi.
  have e := @nu_deformation_lift_step_normal_agreement R h2 n hn p i
    hp hpi hi a V hV hAdV.
  move: h; cbn zeta.
  by rewrite e.
have [_ hLim] := @nu_deformation_lift_chain_flat_limit R h2 n nu p L a
  (fun k => Y (phi k)) (fun i => step i V) hStep.
have hPoly := @nu_deformation_unit_polyhedral_chain R h2 n p a V hp ha hVP
  hSafe.
apply: (@nu_deformation_poly_class_lift R h2 n nu p.+1 S).2.
split=> //.
by exists (chain V); split=> //; exact: hEq.
Qed.
End NuDeformationUnitClassTransfer.
