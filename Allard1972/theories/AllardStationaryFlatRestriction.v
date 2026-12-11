(** Allard (1972), proof of 5.3, p. 450.
    Apply 4.6(3) to a convex open part of the domain
    whose weight is carried by a linear plane. A
    neighbourhood of the origin has positive mass
    when the origin lies in the support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerConvex
  Hom MetricSubsetBackground MeasureUP MeasureBasic MeasurePushforward
  MeasureAlmostUP MeasureSupport MeasureSupportLaws HausdorffMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalWeightRegularity AllardLocalFirstVariation
  AllardLocalVarifoldOpenRestriction AllardFlatSupportTangency AllardStationaryAmbientExtension
  AllardFlatCoordinatesMeasure AllardFlatStationaryConstancy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryFlatRestriction.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).
Local Notation mu U V := (@local_varifold_weight R n k U V).
Local Notation eta U V := (@allard_local_total_first_variation R n k U V).
Local Notation ambient U V := (@allard_local_to_ambient R n k U V).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation F := [set x : X | P x = x].
Local Notation H := (@hausdorff_measure R X k).
Variables (U G : set X) (V : set (L U) -> \bar R).

Theorem allard_5_3_flat_restriction_mass :
  open G -> is_inner_convex G -> G (0:X) -> G `<=` U ->
  allard_local_varifold V -> (mu U V U < +oo)%E -> eta U V U = 0%E ->
  measure_support (mu U V) (0:X) -> measure_almost_everywhere_on (mu U V) G F ->
  exists c : R, 0 < c /\ forall A, A `<=` G -> mu U V A = (c%:E * H (F `&` A))%E.
Proof.
move=> open_G convex_G origin_G G_U is_V finite_V stationary support_0 carries.
pose Z := @allard_local_open_restrict R n k U G V.
have is_Z := @allard_local_open_restrict_varifold R n k U G G_U open_G V is_V.
have measure_mu := allard_local_weight_is_measure is_V.
have finite_Z : (Z setT < +oo)%E.
  have on_G : mu G Z G = Z setT.
    rewrite allard_local_weightE.
    have -> : (fun z : L G => pi (set_val z)) @^-1` G = setT.
      by apply/seteqP; split=> z // _; exact: set_valP z.
    by [].
  rewrite -on_G /Z allard_local_open_restrict_weight setIid.
  exact: le_lt_trans (measure_mono measure_mu G_U) finite_V.
have zero C : C `<=` G -> eta G Z C = 0%E.
  move=> C_G; apply/le_anti/andP; split.
  - rewrite /Z (@allard_local_open_restrict_variation R n k U G G_U open_G V C is_V C_G).
    have bound := measure_mono (allard_local_total_first_variation_is_measure is_V) (subset_trans C_G G_U).
    by rewrite stationary in bound.
  - exact: measure_nonnegative (@allard_local_total_first_variation_is_measure R n k G Z is_Z) C.
have [is_W stationary_W] := @allard_finite_ambient_stationary R n k G Z open_G is_Z finite_Z
  (zero G (@subset_refl X G)).
have carried_Z : mu G Z (~` F) = 0%E.
  rewrite /Z allard_local_open_restrict_weight setIC.
  exact: carries.
have tangent_Z := @allard_4_6_2_flat_support_tangency R n k T G Z open_G is_Z
  (fun C _ C_G => ltac:(by rewrite (zero C C_G) ltey)) carried_Z.
have plane_ae : measure_almost_everywhere_on (ambient G Z) (pi @^-1` G) [set z : GB | z.2 = T].
  rewrite /measure_almost_everywhere_on /allard_local_to_ambient /measure_pushforward.
  have -> : (set_val : L G -> GB) @^-1` (pi @^-1` G `\` [set z : GB | z.2 = T]) =
      (~` [set w : L G | (set_val w).2 = T]).
    apply/seteqP; split=> w; first by move=> [_ h].
    by move=> h; split; first exact: set_valP w.
  exact: tangent_Z.
have [c [c0 law]] := @allard_4_6_3_linear_stationary_weight R n k T (ambient G Z) G
  is_W open_G convex_G origin_G stationary_W carried_Z plane_ae
  (@allard_flat_coordinate_lebesgue_radon R k).
have value A : A `<=` G -> mu U V A = (c%:E * H (F `&` A))%E.
  move=> A_G; rewrite -(law A A_G).
  change (mu U V A = mu G Z A).
  by rewrite /Z allard_local_open_restrict_weight (setIidl A_G).
exists c; split=> //.
have positive := (measure_support_positive_neighborhood measure_mu (measure_support_specification (mu U V))
  (0:X)).1 support_0 G open_G origin_G.
case: (eqVneq c 0)=> [c_zero|c_ne].
  by move: positive; rewrite (value G (@subset_refl X G)) c_zero mul0e ltxx.
by rewrite lt_neqAle eq_sym c_ne c0.
Qed.

End StationaryFlatRestriction.
