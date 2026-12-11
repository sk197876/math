(** Federer (1969), 4.2.26, p. 431. Finite integer cubical
    chains retain the support conditions of 4.2.5. A uniform bound
    on the absolute coefficients bounds the ambient variation,
    since the open cells with distinct centres are disjoint. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric InnerOwnNormTopology
  HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentDomain CurrentSpaces
  CurrentBoundary CurrentSupportGeometry CurrentMassSealed
  CurrentMassFiniteAlgebra CurrentMassBasic CurrentFiniteMassHomogeneity
  CurrentFiniteMassRepresentation CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentVariationSubadditive
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  CubicalSkeleton CubicalSkeletonCurrentCell CubicalSkeletonCurrentCube
  CubicalSkeletonCurrentSpan HausdorffMeasure MeasureUP MeasureBasic
  MeasureAlmostBasic MeasureRestriction MeasurePushforward
  MeasureDisjointSupport
  FiniteCoverMeasureBounds NuDeformationCubicalVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CubicalChains.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation Q z := (@cubical_oriented_cube R h2 k n z).
Local Notation Mt := (@CurrentMass.value R h2 n m Full hFull).
Local Notation rep :=
  (@is_integration_representable_current R h2 n m Full hFull).
Local Notation Gamma T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n m Full hFull T hT).
Local Notation H := (@hausdorff_measure R XT m).
Local Notation spt d := (@current_support R h2 n Full hFull d).
Local Notation bd := (@current_boundary R h2 n k Full hFull).
Variable q : nat.
Variable z : 'I_q -> X.
Variable c : 'I_q -> int.
Hypothesis hZ : forall j, cubical_lattice n m (z j).

(** Source for [nu_deformation_cubical_chain]: the actual oriented
    cube sum of 4.2.5, p. 402, used for the reduction of P in
    the isoperimetric argument of Federer 4.2.26, p. 431. *)
Definition nu_deformation_cubical_chain : C m :=
  \sum_j (c j)%:~R *: Q (z j).

(** Source for [nu_deformation_cubical_chain_laws]: the actual
    finite cubical integer sum remains integral and the support of
    its boundary belongs to the lower skeleton, 4.2.5, p. 402. *)
Lemma nu_deformation_cubical_chain_laws :
  [/\ @is_integral_current R h2 n Full hFull m nu_deformation_cubical_chain,
  spt m nu_deformation_cubical_chain `<=` cubical_skeleton n m &
  spt k (bd nu_deformation_cubical_chain) `<=` cubical_skeleton n k].
Proof.
apply: (@cubical_skeleton_integral_span_chart R h2 k n _).2.
by exists q, z, c.
Qed.

(** Source for [nu_deformation_cubical_cell_measure_sum_bound]:
    the distinct open cube cells in Federer 4.2.5, p. 402, are
    disjoint and measurable. Apply finite additivity to their
    restrictions to A, retaining arbitrary outer sets A. *)
Lemma nu_deformation_cubical_cell_measure_sum_bound (A : set XT) :
  injective z -> (\sum_j H (cubical_cell (z j) `&` A) <= H A)%E.
Proof.
move=> hInj.
pose Cells j := cubical_cell (z j).
pose hH := @hausdorff_measure_is_measure R XT m.
pose mu := measure_restrict H A.
pose hm := @measure_restrict_is_measure R XT H hH A.
have hMeas j : measure_measurable mu (Cells j).
  apply: measure_restrict_measurable.
  exact: (@cubical_cell_hausdorff_measurable R k n (z j) (hZ j)).
have hD j i : j <> i -> forall x, Cells j x -> Cells i x -> False.
  move=> hji x hxj hxi.
  have he := cubical_cell_centre_unique (cubical_lattice_integer (hZ j)).1
    (cubical_lattice_integer (hZ i)).1 hxj hxi.
  exact: (hji (hInj _ _ he)).
have hDis j i : j <> i -> (Cells j `&` Cells i) = set0.
  move=> hji; apply/seteqP; split=> [x [hxj hxi]|x []].
  exact: (hD j i hji x hxj hxi).
have hBound := @measure_disjoint_sum_bound R XT 'I_q mu hm
  setT setT Cells (fun _ _ => subsetT _) (fun j _ => hMeas j)
  (fun j i _ _ hji => hDis j i hji).
rewrite (@finite_type_nonnegative_sum R _
  (fun j : 'I_q => mu (Cells j)) (fun j => measure_nonnegative hm (Cells j)))
  in hBound.
rewrite /mu /measure_restrict setIT in hBound.
apply: (le_trans _ hBound).
apply: lee_sum=> j _; by rewrite setIC.
Qed.

(** Source for [nu_deformation_cubical_chain_variation_bound]:
    the variation of the finite chain with coefficients bounded
    by a is at most a times Hausdorff measure, by 4.1.7 and 4.2.5.
    The bounded residues for 4.2.26, p. 431, use a = nu/2. *)
Lemma nu_deformation_cubical_chain_variation_bound
    (hC : rep nu_deformation_cubical_chain) (a : R) :
  (0 <= a)%R -> injective z -> (forall j, `|((c j)%:~R : R)| <= a) ->
  forall A : set XT, (Gamma nu_deformation_cubical_chain hC A <=
    a%:E * @hausdorff_measure R IT m A)%E.
Proof.
move=> ha hInj hBounds A.
have hLe : (Gamma nu_deformation_cubical_chain hC A <=
    \sum_j (`|((c j)%:~R : R)|%:E * H (cubical_cell (z j) `&` A)))%E.
  suff hInd : (Mt nu_deformation_cubical_chain < +oo)%E /\
      forall hQ : rep nu_deformation_cubical_chain,
        (Gamma nu_deformation_cubical_chain hQ A <=
          \sum_j (`|((c j)%:~R : R)|%:E * H (cubical_cell (z j) `&` A)))%E.
    exact: hInd.2 hC.
  rewrite /nu_deformation_cubical_chain.
  apply: (big_ind2 (fun (V : C m) (b : \bar R) =>
    (Mt V < +oo)%E /\ forall hV : rep V, (Gamma V hV A <= b)%E)).
  - rewrite current_mass_zero; split; first exact: ltry 0.
    move=> hV.
    have hm := current_open_ambient_variation_measure hV.
    have hLe0 := measure_mono hm (subsetT A).
    by rewrite current_open_ambient_variation_total current_mass_zero in hLe0.
  - move=> V b W d [hF hV] [hG hW].
    split.
      have hFG : (Mt V + Mt W < +oo)%E.
        have [u [_ eu]] := current_finite_mass_value hF.
        have [v [_ ev]] := current_finite_mass_value hG.
        by rewrite eu ev -EFinD ltry.
      exact: (le_lt_trans (current_mass_subadditive V W) hFG).
    move=> hVW.
    have hv := @current_finite_mass_representation R h2 n m Full hFull V hF.
    have hw := @current_finite_mass_representation R h2 n m Full hFull W hG.
    rewrite !current_open_ambient_variation_actual /measure_pushforward.
    have hSub := @current_variation_subadditive R h2 n m Full hFull
      V W hv hw hVW (@set_val XT Full @^-1` A).
    apply: (le_trans hSub).
    have hVA := hV hv.
    have hWA := hW hw.
    rewrite current_open_ambient_variation_actual /measure_pushforward in hVA.
    rewrite current_open_ambient_variation_actual /measure_pushforward in hWA.
    exact: (leeD hVA hWA).
  - move=> j _.
    have hN := (cubical_oriented_cube_normal h2 (hZ j)).1.
    have hF := (normal_current_is_flat_finite_mass hN).2.
    split.
      rewrite current_finite_mass_homogeneous //.
      have [b [_ ->]] := current_finite_mass_value hF.
      by rewrite -EFinM ltry.
    move=> hj; rewrite (@nu_deformation_cubical_scalar_variation R h2 n k
      (z j) (hZ j) _ hj A).
    exact: lexx.
pose hH := @hausdorff_measure_is_measure R XT m.
have hW := @nu_deformation_cubical_cell_measure_sum_bound A hInj.
have hCoefficient :
    (\sum_j (`|((c j)%:~R : R)|%:E * H (cubical_cell (z j) `&` A)) <=
      \sum_j (a%:E * H (cubical_cell (z j) `&` A)))%E.
  apply: lee_sum=> j _.
  apply: lee_wpmul2r; first exact: measure_nonnegative hH _.
  by rewrite lee_fin; exact: hBounds j.
have eSum : (\sum_j (a%:E * H (cubical_cell (z j) `&` A)))%E =
    (a%:E * \sum_j H (cubical_cell (z j) `&` A))%E.
  symmetry; apply: ge0_sume_distrr=> j _; exact: measure_nonnegative hH _.
rewrite eSum in hCoefficient.
apply: (le_trans hLe (le_trans hCoefficient _)).
rewrite -inner_own_norm_hausdorff.
have haE : (0 <= a%:E)%E by rewrite lee_fin.
exact: (lee_wpmul2l haE hW).
Qed.
End CubicalChains.
