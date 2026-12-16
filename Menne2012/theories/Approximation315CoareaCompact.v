(** Menne (2010), proof of Lemma 3.15(3), p. 393, also used in
    Menne (2012), Lemma 3.14. Apply Federer 3.2.22(3) to the
    rectifiable carrier of a compact cut of the local varifold.
    In the interior of the cut the weight, common density and
    weighted Jacobian agree with the original local quantities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness NormMetric Hom
  EuclideanProjectionMetric EuclideanProjectionSpace OrthogonalInjectionSpaces
  EuclideanDistributionMeasureContext MetricSubsetBackground
  MeasureUP MeasureBasic MeasureRestriction MeasureDensity MeasureSubsetIntegral
  MeasurePushforward PushforwardMeasurableSets SummableRealFunctionUP
  ContinuousRadonDensity RadonBorelRegularity BorelRegularMeasureUP
  TopologicalBorel ContinuousBorelPreimages HausdorffMeasure RectifiableSetUP
  MeasureRectifiableSubset BorelFamilyBasic SetSequenceDisjointification
  EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  MetricDensities AdmissibleDeformationRectifiableLocal
  PartialFunctionUP PartialFunctionBasic NonnegativeSumSupport.
From Allard Require Import AllardGrassmann AllardVarifolds
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalIntegralCut
  AllardLocalWeightRegularity AllardLocalVarifoldOpenRestriction.
From Menne2012 Require Import NaturalFibreMultiplicity
  FibreDensityMeasurability DefectProjectionJacobian DefectAmbientCoarea.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** The Borel pieces in the compact exhaustion used for Menne (2010),
    proof of Lemma 3.15(3), p. 393. Each piece lies in the open part
    of its cut, where the original density and variation are local. *)
Lemma menne_3_15_compact_partition (R : realType) (n : nat)
    (U B : set (inner_metric_space (@euclidean_inner_productP R n))) :
  open U -> borel_set B -> B `<=` U ->
  exists K O F : nat -> set (inner_metric_space (@euclidean_inner_productP R n)),
    [ /\ (forall i, compact (K i) /\ K i `<=` U),
      (forall i, open (O i) /\ O i `<=` K i),
      (forall i, borel_set (F i) /\ F i `<=` O i /\ F i `<=` B),
      (forall i j, i != j -> forall x, F i x -> F j x -> False) &
      B = \bigcup_i F i ].
Proof.
move=> open_U borel_B B_U.
have [K [O [K_laws O_laws _ cover_U]]] := @open_set_compact_exhaustion R n U open_U.
pose E i := B `&` O i.
pose F := set_sequence_disjointify E.
have borel_E i : borel_set (E i).
  exact: (borel_family_binary_intersection (borel_sets_family _)
    borel_B (open_borel_set (O_laws i).1)).
have borel_prefix i : borel_set (set_sequence_prefix E i).
  elim: i=> [|i induction].
  - rewrite set_sequence_prefix_zero.
    exact: open_borel_set open0.
  - rewrite set_sequence_prefix_succ.
    exact: (borel_family_binary_union (borel_sets_family _) induction (borel_E i)).
exists K, O, F; split=> //.
- move=> i; split; first exact: borel_set_difference (borel_E i) (borel_prefix i).
  by split=> x [[Bx Ox] _].
- exact: set_sequence_disjointify_disjoint.
- rewrite /F set_sequence_disjointify_union.
  apply/seteqP; split=> x.
  + move=> Bx; have [i _ Ox] := cover_U x (B_U x Bx).
    by exists i; first exact: I.
  + by move=> [i _ [Bx _]].
Qed.

Section Approximation315CoareaCompact.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation HK := (@hausdorff_measure R Y k).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Variable p : orthogonal_projection_metric_space R n k.
Local Notation pmap := (euclidean_projection_linear p).
Local Notation P := (hom_of_linear pmap).
Variable U : set X.
Local Notation G := (@metric_subset R GB (pi @^-1` U)).
Variable V : set G -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation mu := (@local_varifold_weight R n k U V).
Local Notation cut K := (@allard_local_base_cut R n k U V K).

(** Source for [menne_3_15_local_jacobian_measure]: Menne (2010),
    proof of Lemma 3.15(3), p. 393. The measure ν integrates the
    tangential Jacobian of T. In orthogonal coordinates its integrand
    is the k-dimensional Jacobian of p on the plane in the bundle. *)
Definition menne_3_15_local_jacobian_measure : set X -> \bar R :=
  menne_defect_jacobian_measure P ambient.

Local Notation nu := menne_3_15_local_jacobian_measure.

Lemma menne_3_15_local_jacobian_measure_laws :
  allard_local_varifold V ->
  is_measure nu /\ forall B : set X, borel_set B -> measure_measurable nu B.
Proof.
move=> [measure_V radon_V].
have measure_ambient : is_measure ambient := measure_pushforward_is_measure _ measure_V.
have nonnegative z : 0 <= menne_defect_bundle_jacobian P z.
  exact: (andP (@menne_defect_bundle_jacobian_bounds R k n P
    (orthogonal_projection_map_projection p) z)).1.
have ae := @continuous_radon_density_nonnegative R GB ambient measure_ambient
  (menne_defect_bundle_jacobian P) nonnegative.
have measure_density := @measure_with_density_is_measure R GB ambient measure_ambient
  (real_total_integrand (menne_defect_bundle_jacobian P)) ae.
rewrite /menne_3_15_local_jacobian_measure /menne_defect_jacobian_measure /varifold_weight.
split; first exact: (@measure_pushforward_is_measure R GB X pi _ measure_density).
move=> B borel_B.
apply: pushforward_measurable_from_preimage.
apply: (@measure_with_density_measurable R GB ambient measure_ambient
  (real_total_integrand (menne_defect_bundle_jacobian P)) (pi @^-1` B) ae).
apply: pushforward_measurable_from_preimage.
apply: (borel_regular_borel_measurable measure_V
  (radon_borel_regular measure_V radon_V)).
have cont_pi := @grassmann_bundle_point_continuous R n k.
have cont_inc := @metric_subset_inclusion_continuous R GB (pi @^-1` U).
apply: (continuous_borel_preimage cont_inc).
exact: (continuous_borel_preimage cont_pi borel_B).
Qed.

Lemma menne_3_15_local_jacobian_cut (K B : set X) :
  allard_local_varifold V -> compact K -> K `<=` U -> B `<=` K ->
  menne_defect_jacobian_measure P (cut K) B = nu B.
Proof.
move=> varifold_V compact_K K_U B_K.
rewrite /menne_3_15_local_jacobian_measure /menne_defect_jacobian_measure
  /measure_pushforward.
apply: (@allard_local_base_cut_density_agreement R n k U V K (pi @^-1` B)
  (real_total_integrand (menne_defect_bundle_jacobian P)) varifold_V compact_K K_U).
by move=> z hz; exact: B_K _ hz.
Qed.

(** Source for [menne_3_15_coarea_compact]: Menne (2010), proof of
    Lemma 3.15(3), p. 393, using Federer 3.2.22(3). On a Borel
    portion inside a compact cut, the integral of the fibre sum of
    the natural density equals the weighted Jacobian measure. *)
Theorem menne_3_15_coarea_compact (K O B : set X) (W : set Y) :
  (k <= n)%N -> open U -> is_local_integral_varifold V ->
  compact K -> K `<=` U -> open O -> O `<=` K ->
  borel_set B -> B `<=` O ->
  is_measure_m_rectifiable HK k W -> measure_measurable HK W ->
  (forall x, B x -> W (pmap x)) ->
  is_measure_subset_integral Leb W (partial_function_total
    (@menne_natural_fibre_sum R X Y pmap B
      (@menne_natural_density_value R XN mu k))) (nu B).
Proof.
move=> dimension open_U integral_V compact_K K_U open_O O_K
  borel_B B_O rectifiable_W measurable_W projected_W.
have varifold_V := integral_V.1.
pose VK := cut K.
pose muK := varifold_weight VK.
have integral_K := allard_local_integral_cut open_U compact_K K_U integral_V.
have B_K : B `<=` K := subset_trans B_O O_K.
have coarea := @menne_defect_integral_ambient_coarea R k n p VK dimension
  integral_K B K W borel_B B_K compact_K rectifiable_W measurable_W projected_W.
have same_measure : @measure_restrict R XN muK O = @measure_restrict R XN mu O.
  apply: funext=> S.
  rewrite /measure_restrict /muK /VK allard_local_base_cut_weight.
  have subset : O `&` S `<=` K by move=> x [Ox _]; exact: O_K x Ox.
  by rewrite (setIidl subset).
have open_ON : @open XN O.
  exact: (continuousP (fun x : XN => (x : X))).1
    (@euclidean_distribution_norm_to_inner R n) O open_O.
have same_graph x c : O x ->
    partial_function_graph (@metric_density R XN k muK) x c <->
    partial_function_graph (@metric_density R XN k mu) x c.
  move=> Ox.
  rewrite -(@metric_density_open_restrict_graph R XN k muK O x c open_ON Ox)
    same_measure.
  exact: metric_density_open_restrict_graph open_ON Ox.
have same_value x : B x -> @menne_natural_density_value R XN muK k x =
    @menne_natural_density_value R XN mu k x.
  move=> Bx.
  case: (pselect (exists j : nat,
      partial_function_graph (@metric_density R XN k muK) x (j%:R)%:E))
    => [[j density_K]|none_K].
  - have density := (same_graph x _ (B_O x Bx)).1 density_K.
    by rewrite (menne_natural_density_valueE density_K)
      (menne_natural_density_valueE density).
  - rewrite /menne_natural_density_value.
    case: pselect=> [exists_K|_]; first by exfalso; apply: none_K.
    case: pselect=> [[j density]|_] //.
    exfalso; apply: none_K; exists j.
    exact: (same_graph x _ (B_O x Bx)).2 density.
have same_fibre : @menne_natural_fibre_sum R X Y pmap B
    (@menne_natural_density_value R XN muK k) =
    @menne_natural_fibre_sum R X Y pmap B
    (@menne_natural_density_value R XN mu k).
  apply: funext=> y.
  rewrite /menne_natural_fibre_sum.
  by apply: nonnegative_sum_ext=> x [Bx _]; rewrite (same_value x Bx).
have jacobian_agrees := @menne_3_15_local_jacobian_cut K B
  varifold_V compact_K K_U B_K.
have hull_measure : HK = Leb.
  by apply: funext=> S; exact: (euclidean_hausdorff_spherical_lebesgue S).1.
by rewrite same_fibre jacobian_agrees hull_measure in coarea.
Qed.

End Approximation315CoareaCompact.
