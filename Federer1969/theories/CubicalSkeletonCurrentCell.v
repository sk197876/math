(** Federer (1969), 4.2.5, p. 402: "e_lambda | W'(z) orients W'(z)".
    For z in Z^n_m with m = k + 1 and lambda in Lambda(n,m) with
    im lambda = {i : z_i is even}, proved here: the cube W'(z) is an
    m dimensional submanifold of class 1 of R^n; the constant field
    e_lambda is an orienting field of W'(z) in the sense of 4.1.31,
    p. 389; H^m(W'(z) n K) < oo for every compact K; W'(z) is H^m
    measurable; the chart L_z is Lipschitzian for the inner product
    metrics, and the open unit box W is bounded. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient SubspaceCarrier RealNormUP
  NormMetric NormDifferentialUP NormDifferentialLinear
  NormDifferentialArithmetic NormOpenDomainLaws NormBoundedLinearTopology
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanLinearMaps CurrentEuclideanLinearSmooth
  ExteriorGrading ExteriorMaps ExteriorNorm FiniteExteriorPowers
  GradedComponents ExteriorAlgebra ExteriorIndices LambdaComplements
  ExteriorOperatorEstimate EuclideanLinearJacobian AssociatedSubspace
  CurrentCoefficientNorms LipschitzUP LipschitzBasic
  TangentConeUP TangentConeLocal TangentConeTranslation
  EuclideanSubmanifoldUP SubmanifoldOpenRestriction SubmanifoldOrientationUP
  SubmanifoldConstantPlaneOrientation
  HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP
  TopologicalBorel MeasureUP MeasureBasic CompactLipschitzImageMass
  EuclideanLebesgueHaar
  CoveringFamilyUP CoveringFamilyLaws MetricClosedBalls
  MetricBoundedClosureLaws EuclideanCoordinateLoneBound
  CubicalSkeletonParity CubicalSkeleton CubicalSkeletonTopology
  CubicalSkeletonStrata CubicalRetractionGeometry
  CubicalSkeletonCurrentChart CubicalSkeletonCurrentCube
  CubicalSkeletonCurrentFrame.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalSkeletonCurrentCell.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables k n : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation IX := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation IY := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation V := (exterior_power X m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Variable z : X.
Hypothesis hz : cubical_lattice n m z.
Variable lam : Lambda n m.
Hypothesis hlam : forall i : 'I_n, (i \in val lam) = cubical_even (z i).
Local Notation e_lam := (e_lambda (@coordinate_basis R n) (val lam)).
Local Notation L := (@cubical_cube_chart R n m z).
Local Notation B := (cubical_cell z).
Local Notation BT := [the topologicalType of set_type (B : set XT)].

(** Source for [cubical_cell_submanifold]: supporting lemma; W'(z) is an m
    dimensional submanifold of class 1 of R^n, the intersection of the stratum
    W'_m ~ W'_(m-1) with an open cube, Federer 4.2.5, p. 402 ("W'_m ~ W'_(m-1)
    is an m dimensional submanifold of R^n whose components are the cubes
    W'(z)"). *)
Lemma cubical_cell_submanifold : @is_euclidean_submanifold R n m 1 B.
Proof.
rewrite -(federer_4_2_5_stratum_local hz) setIC.
exact: euclidean_submanifold_open_restriction
  (@federer_4_2_5_stratum_submanifold R n m 1) (@cubical_open_cube_open R n z).
Qed.

(** Source for [cubical_cell_orienting_field]: supporting lemma; "e_lambda|W'(z)
    orients W'(z)" (Federer 4.2.5, p. 402) in the sense of 4.1.31, p. 389: the
    tangent cone of W'(z) at each point is the subspace associated with
    e_lambda. *)
Lemma cubical_cell_orienting_field :
  @is_submanifold_orienting_field R h2 n m B (fun _ : BT => (e_lam : VT)).
Proof.
have [hSimple hUnit2] := @cubical_lambda_simple_unit R n m lam.
have hUnit : EN e_lam = 1.
  by rewrite (bool_irrelevance h2 (euclidean_two_nonzero R)).
constructor.
- exact: (@cst_continuous BT VT e_lam).
- by move=> b.
- by move=> b.
move=> b; have hb : B (set_val b) := set_valP b.
move: hb; move: (set_val b)=> a ha.
have [hzi _] := cubical_lattice_integer hz.
pose P := [set x : X | forall i, cubical_odd (z i) -> x i = z i].
have hBP : B = cubical_open_cube z `&` P := federer_4_2_5_cell_plane hzi.
have hbTP : (cubical_open_cube z `&` P) a by rewrite -hBP.
have hbT : cubical_open_cube z a := hbTP.1.
have hbP : P a := hbTP.2.
have hInt : norm_domain_interior NX (cubical_open_cube z) a.
  apply/(norm_domain_interior_neighbourhood hNX).
  by move: (@cubical_open_cube_open R n z); rewrite openE=> /(_ _ hbT).
have hP : [set x | P (a + x)] = [set v | FedererSimple.T e_lam v].
  apply/seteqP; split=> v hv.
  - apply/(@cubical_lambda_associated R n m z hz lam hlam)=> i hi.
    apply: (@addrI _ (z i)); rewrite addr0 -{1}(hbP i hi).
    by have := hv i hi; rewrite ffunE.
  - move=> i hi; rewrite ffunE (hbP i hi).
    by rewrite ((@cubical_lambda_associated R n m z hz lam hlam v).1
      hv i hi) addr0.
rewrite hBP setIC.
rewrite (@norm_tangent_open_restriction R X NX P (cubical_open_cube z)
  a hInt).
rewrite -(norm_tangent_source_translation NX P a) hP.
have hField :=
  @simple_plane_constant_orienting_field R h2 n m e_lam hSimple hUnit.
have h0 : [set v | FedererSimple.T e_lam v] 0 :=
  FedererSimple.associated_zero e_lam.
exact: (submanifold_orienting_tangent hField (exist _ 0 (mem_set h0))).
Qed.

(** Source for [cubical_cube_chart_inner_lipschitz]: supporting lemma; L_z is
    Lipschitzian for the inner product metrics, as needed for 4.1.25 (p. 383),
    Federer 4.2.5, p. 402. *)
Lemma cubical_cube_chart_inner_lipschitz :
  @is_metric_lipschitz R IY IX setT L.
Proof. exact: (@cubical_cube_chart_lipschitz R k n z hz). Qed.

(** Source for [cubical_cell_hausdorff_finite]: supporting lemma; H^m(W'(z) n K)
    < oo for every compact K, the finiteness hypothesis of 4.1.31 (p. 389),
    since W'(z) lies in the Lipschitzian image L_z(Clos W) of a compact set,
    Federer 4.2.5, p. 402. *)
Lemma cubical_cell_hausdorff_finite (K : set XT) :
  compact K -> K `<=` (fun _ : X => True) ->
  (@hausdorff_measure R XT m (B `&` K) < +oo)%E.
Proof.
move=> _ _.
have hH := @hausdorff_measure_is_measure R XT m.
have hBox : @compact IY (@cubical_closed_unit_box R m).
  exact: (@euclidean_closed_box_compact R m (fun _ => -1) (fun _ => 1)).
have hImage := compact_lipschitz_image_finite_hausdorff_mass
  cubical_cube_chart_inner_lipschitz hBox.
apply: (le_lt_trans _ hImage).
rewrite -inner_own_norm_hausdorff.
apply: (measure_mono hH)=> x [hx _].
rewrite (cubical_cube_chart_closed_image hz).
by move=> i; have := hx i; case: ifP=> _ // /ltW.
Qed.

(** Source for [cubical_cell_hausdorff_measurable]: supporting lemma; W'(z) is a
    Borel set, hence H^m measurable (2.10.2(1), p. 171, and 2.2.3, p. 61),
    Federer 4.2.5, p. 402. *)
Lemma cubical_cell_hausdorff_measurable :
  measure_measurable (@hausdorff_measure R XT m) B.
Proof.
apply: (borel_regular_borel_measurable (@hausdorff_measure_is_measure R XT m)
  (@hausdorff_measure_borel_regular R XT m)).
have [hzi _] := cubical_lattice_integer hz.
have -> : B = cubical_open_cube z `\` ~` cubical_closed_cell z.
  rewrite setDE setCK; apply/seteqP; split=> x.
  - move=> hx; split; last by move=> i; have := hx i; case: ifP=> _ // /ltW.
    by move: hx; rewrite (federer_4_2_5_cell_plane hzi)=> -[].
  - move=> [ho hc] i; have := hc i; case: ifP=> _ // _; exact: ho i.
apply: borel_set_difference.
  exact: open_borel_set (@cubical_open_cube_open R n z).
exact: borel_set_complement
  (closed_borel_set (@cubical_closed_cell_closed R n z)).
Qed.

(** Source for [cubical_unit_box_bounded]: supporting lemma; the open unit box W
    = (-1, 1)^m of Federer 4.2.3, p. 399, is bounded. *)
Lemma cubical_unit_box_bounded :
  @metric_set_bounded R IY (@cubical_unit_box R m).
Proof.
pose r : R := m%:R.
have hBall : @metric_set_bounded R IY (metric_closed_ball (0:IY) r).
  apply: covering_closed_ball_bounded; by rewrite /r ler0n.
apply: (@metric_bounded_subset R IY (@cubical_unit_box R m)
  (metric_closed_ball (0:IY) r) _ hBall).
move=> x hX.
change (is_true (mdist (0:IY) x <= r)).
rewrite metric_sym inner_metric_distanceE subr0.
apply: (le_trans (@euclidean_coordinate_lone_bound R m x)).
have hCoordinates : forall i, `|x i| <= 1.
  move=> i; rewrite ler_norml; have /andP [ha hb] := hX i.
  by apply/andP; split; exact: ltW.
have hSum : (\sum_(i : 'I_m) `|x i|) <= \sum_(i : 'I_m) (1:R).
  by apply: ler_sum=> i _; exact: hCoordinates.
by rewrite sumr_const card_ord in hSum.
Qed.

End CubicalSkeletonCurrentCell.

Section CubicalCellOrientationEndpoint.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables k n : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).

(** Source for [federer_4_2_5_cell_orientation]: Federer (1969), 4.2.5, p. 402,
    direct formalisation of "because e_lambda|W'(z) orients W'(z)": for z in
    Z^n_m (m = k + 1) and lambda in Lambda(n,m) with im lambda = {i : z_i is
    even}, the cube W'(z) is an m dimensional submanifold of class 1 of R^n,
    e_lambda | W'(z) orients W'(z) in the sense of 4.1.31, p. 389, and H^m(W'(z)
    n K) < oo for every compact K. *)
Theorem federer_4_2_5_cell_orientation (z : X) (lam : Lambda n m) :
  cubical_lattice n m z ->
  Lambda_set lam = [set i : 'I_n | cubical_even (z i)]%SET ->
  [/\ @is_euclidean_submanifold R n m 1 (cubical_cell z),
    @is_submanifold_orienting_field R h2 n m (cubical_cell z)
      (fun _ : [the topologicalType of set_type (cubical_cell z : set XT)] =>
        (e_lambda (@coordinate_basis R n) (val lam) : VT)) &
    forall K : set XT, compact K ->
      (@hausdorff_measure R XT m (cubical_cell z `&` K) < +oo)%E].
Proof.
move=> hz hlam; split.
- exact: (@cubical_cell_submanifold R k n z hz).
- exact: (@cubical_cell_orienting_field R h2 k n z hz lam
    (@cubical_lambda_set_mem R n m z lam hlam)).
- move=> K hK.
  exact: (@cubical_cell_hausdorff_finite R k n z hz K hK (fun _ _ => I)).
Qed.

End CubicalCellOrientationEndpoint.
