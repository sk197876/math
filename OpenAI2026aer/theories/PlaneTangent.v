(** OpenAI (2026), proof of Theorem 1.1, and blueprint ce:new-typical.
    At a stationary point the tangent varifolds are stationary by
    Allard (1972), 4.12(2), p. 442. Their support lies in the approximate
    tangent plane. Apply the flat case of 4.6(2)–(3), p. 438, and
    determine the constant by 3.4(2), p. 431. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology sequences normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerConvex HilbertFormCompactness Hom MetricSubsetBackground
  MetricClosedBalls MetricDensities EuclideanBallVolume HausdorffMeasure
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureAlmostUP MeasureAlmostBasic MeasureNullModification PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardRectifiableVarifolds AllardFirstVariation AllardFirstVariationFunctional
  AllardLocalVarifolds AllardLocalFirstVariation AllardWholeSpaceVarifold
  AllardFlatSupportTangency AllardFlatCoordinatesMeasure AllardFlatStationaryConstancy
  AllardPlaneCarrier AllardPlaneDiskVolume AllardVarifoldBlowup AllardVarifoldTangents
  AllardFirstVariationBlowup AllardMetricDensityRepresentation AllardBlowupSubsequence
  AllardWeakTopology.
From OpenAI2026aer Require Import BlowupSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Import numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PlaneTangent.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation L := (@metric_subset R GB (pi @^-1` [set: X])).
Local Notation H := (@hausdorff_measure R X k).
Local Notation B := (@metric_closed_ball R X).
Local Notation omega := (euclidean_unit_ball_volume R k).
Local Notation WS := (allard_weak_space R GB).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation plane := [set x : X | P x = x].

(** Source for [aer_plane_varifold]: blueprint ce:new-typical,
    the plane varifold of constant multiplicity d. *)
Definition aer_plane_varifold (d : R) (A : set GB) :=
  (d%:E * @set_varifold R n k plane A)%E.

(** Source for [aer_plane_constancy]: blueprint thm:main.
    Allard (1972), 4.6(2)–(3), p. 438, applied on the whole space. *)
Lemma aer_plane_constancy (W : set GB -> \bar R) (d : R) :
  (0 < k)%N -> is_varifold W -> is_stationary_first_variation W ->
  measure_almost_everywhere (varifold_weight W) plane ->
  varifold_weight W (B 0 1) = (d * omega)%:E ->
  W = aer_plane_varifold d.
Proof.
move=> k0 is_W stationary carried unit_mass.
pose Z := allard_whole_space_varifold W.
pose eta := @allard_local_total_first_variation R n k setT Z.
have is_Z := allard_whole_space_varifold_radon is_W.
have stationary_W := (stationary_total_first_variation is_W).1 stationary.
have zero : eta setT = 0%E.
  by rewrite /eta /Z (allard_whole_space_variation_open is_W openT).
have finite C : compact C -> C `<=` setT -> (eta C < +oo)%E.
  move=> _ sub.
  have m := allard_local_total_first_variation_is_measure is_Z.
  by rewrite /eta /Z (measure_null_subset m sub zero) ltey.
have carried_Z : varifold_weight (allard_local_to_ambient Z) (~` plane) = 0%E.
  by rewrite /Z allard_whole_space_varifold_ambient.
have tangent_Z := @allard_4_6_2_flat_support_tangency R n k T setT Z openT is_Z finite carried_Z.
have tangent : measure_almost_everywhere W [set z : GB | z.2 = T].
  rewrite -(@allard_whole_space_varifold_ambient R n k W).
  exact: tangent_Z.
have tangent_on : measure_almost_everywhere_on W (pi @^-1` setT) [set z : GB | z.2 = T].
  by apply: (measure_null_subset (varifold_measure is_W) _ tangent)=> z [_ hz].
have convex : @is_inner_convex R E setT by move=> x y _ _ t _ _.
have [c [_ weight]] := @allard_4_6_3_linear_stationary_weight R n k T W setT
  is_W openT convex Logic.I stationary_W carried tangent_on
  (@allard_flat_coordinate_lebesgue_radon R k).
have same : c = d.
  have disk := (@allard_plane_disk_volume R n k T 1 ltr01).2.
  rewrite (weight _ (subsetT _)) disk expr1n mulr1 -EFinM in unit_mass.
  have ne : omega != 0 by rewrite gt_eqF //; exact: (euclidean_unit_ball_volumeE R k).2.
  exact: (mulIf ne (EFin_inj unit_mass)).
pose graph (x : X) : GB := (x,T).
have rectifiable := @allard_plane_carrier_rectifiable R n k T k0.
apply: funext=> A.
have graph_law : W A = varifold_weight W (graph @^-1` A).
  apply: (@measure_null_modification_value R GB W (varifold_measure is_W) A
    (pi @^-1` (graph @^-1` A)) _ tangent).
  move=> [x S] agree.
  have -> : S = T by apply: contrapT=> different; exact: agree different.
  by [].
rewrite graph_law (weight _ (subsetT _)) same /aer_plane_varifold.
by rewrite (@allard_plane_varifold_graph R n k T plane rectifiable (subset_refl _)).
Qed.

Variables (V : set GB -> \bar R) (a : X) (d : R).
Local Notation mu := (varifold_weight V).

(** Source for [aer_unique_plane_tangent]: blueprint thm:main.
    The exponent in the density of the first variation is k minus one. *)
Lemma aer_unique_plane_tangent (W : set GB -> \bar R) :
  (0 < k)%N -> is_varifold V ->
  partial_function_graph (metric_density k mu) a d%:E ->
  partial_function_graph (@approximate_tangent_plane R n k mu) a T ->
  upper_metric_density k.-1 (total_first_variation V) a = 0%E ->
  varifold_tangents V a W -> W = aer_plane_varifold d.
Proof.
move=> k0 is_V density plane_at zero tangent.
have [is_W _] := (@varifold_tangents_blowup R n k V a W is_V).1 tangent.
have stationary : is_stationary_first_variation W.
  have variation_law (l : nat) (Y Z : set (grassmann_bundle R n l) -> \bar R) :
      (0 < l)%N -> is_varifold Y ->
      upper_metric_density l.-1 (total_first_variation Y) a = 0%E ->
      varifold_tangents Y a Z -> is_stationary_first_variation Z.
    by case: l Y Z=> [|l] Y Z // _; exact: (@allard_4_12_2 R n l Y Z a).
  exact: variation_law k0 is_V zero tangent.
apply: (aer_plane_constancy k0 is_W stationary
  (aer_tangent_carried_by_plane is_V tangent plane_at)).
have density_norm := (@allard_density_graph_inner_norm R n k a mu d%:E).2 density.
by rewrite (@allard_3_4_2 R n k V W a d 1 is_V density_norm tangent ltr01) expr1n mulr1.
Qed.

(** Source for [aer_plane_blowup_limit]: blueprint ce:new-typical,
    the first limit in eq:ce:typical. The weak topology tests both
    coordinates of the Grassmann bundle. *)
Theorem aer_plane_blowup_limit :
  (0 < k)%N -> is_varifold V ->
  partial_function_graph (metric_density k mu) a d%:E ->
  partial_function_graph (@approximate_tangent_plane R n k mu) a T ->
  upper_metric_density k.-1 (total_first_variation V) a = 0%E ->
  (fun t : R => (varifold_blowup V a t : WS)) @ +oo --> (aer_plane_varifold d : WS).
Proof.
move=> k0 is_V density plane_at zero.
have upper : (upper_metric_density k mu a < +oo)%E.
  by rewrite ((metric_density_graph _ _ _ _).1 density).1 ltry.
move=> A near_A.
apply: contrapT=> fails.
have select j : exists t : R, j.+1%:R <= t /\ ~ A (varifold_blowup V a t).
  apply: contrapT=> none; apply: fails.
  apply: (filterS _ (nbhs_pinfty_ge (num_real (j.+1%:R : R))))=> t jt.
  by apply: contrapT=> outside; apply: none; exists t.
have [c property] := choice select.
have c1 j : 1 <= c j by apply: le_trans (property j).1; rewrite ler1n.
have infinite : c @ \oo --> +oo.
  apply/cvgryPge=> b.
  have beyond := archi_boundP (normr_ge0 b).
  exists (Num.Def.archi_bound `|b|)=> // j hj.
  apply: le_trans _ (property j).1.
  apply: ltW (lt_le_trans (le_lt_trans (ler_norm b) beyond) _).
  by rewrite ler_nat; exact: leq_trans hj (leqnSn j).
have [p [W [_ tangent weak]]] := @allard_blowup_tangent_subsequence R n k V a c
  is_V upper c1 infinite.
have equal := aer_unique_plane_tangent k0 is_V density plane_at zero tangent.
rewrite equal in weak.
have [j _ after] := weak A near_A.
exact: (property (p j)).2 (after j (leqnn j)).
Qed.
End PlaneTangent.
