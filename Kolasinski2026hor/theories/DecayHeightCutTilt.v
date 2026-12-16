(** Kolasiński, Lemmas 9.17 and 9.19. Restrict the stationary
    varifold to the open ball used for the defect equation. The
    comparison tilt integral on the smaller cylinder is unchanged. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology MetricSubsetBackground CoveringFamilyUP MeasureDensity MeasurePushforward
  MeasureSubsetIntegral MeasureBoundGraphEquivalence PartialZeroExtension SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalVarifoldOpenRestriction.
From MK2 Require Import HeightCylinderGeometry DecayExcess Section8FieldTiltMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayHeightCutTilt.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation proj F := (set_val (F : GA) : Hom (E n) (E n)).
Local Notation op := (@euclidean_operator_norm R n n).
Variables (W O : set (X n)) (V : set (@metric_subset R GB (pi @^-1` W)) -> \bar R).
Variables (T : GA) (p : Hom (E n) (E m)) (s : R) (A : set (X m)) (P : X m -> GA).
Local Notation C := (@mk2_closed_cylinder R n m T (0:X n) s s).
Local Notation ambient := (@allard_local_to_ambient R n m O (@allard_local_open_restrict R n m W O V)).
Local Notation tilt := (fun z : GB => (op (proj z.2-proj (P (p z.1))))^+2).

Theorem mk2_9_24_cut_comparison_tilt :
  allard_local_varifold V -> open O -> O `<=` W -> C `<=` O -> (forall z, C z -> A (p z)) ->
  @mk2_9_8_psi R m l W T (0:X n) s V p A P =
  @mk2_9_8_normalised_excess R s m
    (measure_subset_upper_integral ambient (pi @^-1` C) (real_total_integrand tilt)).
Proof.
move=> local_V open_O O_W C_O projected.
have cylinder : @mk2_9_8_graph_cylinder R m l W T (0:X n) s p A = C.
  apply/seteqP; split=> z; first by move=> [[_ Cz] _].
  move=> Cz; split; last exact: projected z Cz.
  by split; first exact: O_W z (C_O z Cz).
have included : pi @^-1` C `<=` pi @^-1` O by move=> z near; exact: C_O _ near.
have transfer := @allard_local_open_restrict_with_density R n m W O open_O V
  (real_total_integrand tilt) (pi @^-1` C) local_V included.
rewrite !measure_with_density_laws in transfer.
rewrite /mk2_9_8_psi cylinder transfer /measure_subset_upper_integral.
congr (@mk2_9_8_normalised_excess R s m _).
apply: measure_upper_integral_graph_equivalent=> z value.
case: (pselect ((pi @^-1` C) z))=> on_cyl.
- rewrite !(partial_function_zero_extension_on _ _ _ on_cyl) !real_total_integrand_graph.
  have opposite : proj (P (p z.1))-proj z.2 = -(proj z.2-proj (P (p z.1))) by rewrite opprB.
  by rewrite opposite /op (hom_operator_norm_opp (IP n) (IP n) (@coordinate_basisP R n)).
by rewrite !(partial_function_zero_extension_off _ _ _ on_cyl).
Qed.

Theorem mk2_9_24_comparison_field_squared_tilt (tau : X n -> Hom (E n) (E n)) :
  C `<=` W -> (forall z, C z -> A (p z)) -> (forall z, C z -> tau z=proj (P (p z))) ->
  @mk2_9_8_psi R m l W T (0:X n) s V p A P =
  @mk2_9_8_normalised_excess R s m (@mk2_field_squared_tilt R n m tau (allard_local_to_ambient V) C).
Proof.
move=> C_W projected agrees.
have cylinder : @mk2_9_8_graph_cylinder R m l W T (0:X n) s p A = C.
  apply/seteqP; split=> z; first by move=> [[_ Cz] _].
  move=> Cz; split; last exact: projected z Cz.
  by split; first exact: C_W z Cz.
rewrite /mk2_9_8_psi cylinder /mk2_field_squared_tilt /measure_pushforward measure_with_density_laws
  /measure_subset_upper_integral.
congr (@mk2_9_8_normalised_excess R s m _).
apply: measure_upper_integral_graph_equivalent=> z value.
case: (pselect ((pi @^-1` C) z))=> on_cyl.
- rewrite !(partial_function_zero_extension_on _ _ _ on_cyl) !real_total_integrand_graph /mk2_field_squared_tilt_weight.
  have opposite : proj (P (p z.1))-proj z.2 = -(proj z.2-tau z.1) by rewrite (agrees z.1 on_cyl) opprB.
  by rewrite opposite /op (hom_operator_norm_opp (IP n) (IP n) (@coordinate_basisP R n)).
by rewrite !(partial_function_zero_extension_off _ _ _ on_cyl).
Qed.

End DecayHeightCutTilt.
