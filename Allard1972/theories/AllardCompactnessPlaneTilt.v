(** Allard (1972), proof of 6.3, p. 458. The operator
    norm of the difference from the fixed projection is
    a continuous weight on the bundle. This is the weight
    of the tilt measure in the selection of good centres. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom FiniteCoordinates HomSpaceTopology EuclideanHomOperator NormMetricScaleContinuity MetricSubsetBackground
  TopologicalProductMaps
  RealMetricBackground MeasureUP MeasureBasic MeasurePushforward PushforwardMeasurableSets
  MeasureDensity MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci RadonMeasureUP
  RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel MeasureSubsetIntegral
  SummableRealFunctionUP ContinuousRadonDensity ContinuousBorelPreimages.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardOrthogonalProjectors AllardProjectionGapDecomposition AllardOrthogonalComplement
  AllardSplittingLocal AllardSliceSelection AllardImageVarifoldMaps.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessPlaneTilt.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation GA := (projection_grassmann R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation P S := (set_val (S : GA) : Hom E E).
Local Notation op := (@euclidean_operator_norm R n n).
Variable T : GA.

Definition allard_6_3_tilt_weight (z : GB) := op (P z.2-P T).
Local Notation w := allard_6_3_tilt_weight.

Lemma allard_6_3_tilt_weight_continuous : continuous (w : GB -> R^o).
Proof.
have continuous_gap : continuous (fun S : GA => (op (P S-P T) : R^o)).
  apply: (@metric_fixed_lipschitz_continuous R GA [the metricType R of real_line_metric R]
    (fun S => op (P S-P T)) 1 ler01)=> S U.
  rewrite real_line_metric_distanceE mul1r projection_grassmann_distanceE.
  pose a := P S-P T.
  pose b := P U-P T.
  have comparison : `|op a-op b| <= op (a-b).
    have forward := @hom_operator_norm_sub_bound R E E _ _ IP IP n _ (@coordinate_basisP R n) b a.
    have reverse := @hom_operator_norm_sub_bound R E E _ _ IP IP n _ (@coordinate_basisP R n) a b.
    change (is_true (op a <= op b + op (a-b))) in forward.
    change (is_true (op b <= op a + op (b-a))) in reverse.
    have symm : op (b-a) = op (a-b) :=
      @hom_operator_norm_distC R E E _ _ IP IP n _ (@coordinate_basisP R n) b a.
    rewrite symm in reverse.
    rewrite ler_norml; apply/andP; split; lra.
  have difference : a-b = P S-P U by rewrite /a /b opprB addrA subrK.
  rewrite difference in comparison.
  apply: le_trans comparison _.
  exact: (@hom_space_operator_le R E E _ _ IP IP n _ (@coordinate_basisP R n) (P S-P U)).
move=> z.
exact: (continuous_comp (@grassmann_bundle_plane_continuous R n k z) (@continuous_gap z.2)).
Qed.

Lemma allard_6_3_tilt_weight_range z : 0 <= w z <= 1.
Proof.
apply/andP; split; first exact: hom_operator_norm_nonnegative.
have projector_S := projection_grassmannP z.2.
have projector_T := projection_grassmannP T.
have idS := orthogonal_projector_idempotent projector_S.
have symS := orthogonal_projector_symmetric projector_S.
have idT := orthogonal_projector_idempotent projector_T.
have symT := orthogonal_projector_symmetric projector_T.
rewrite /w (allard_projection_gap_maximum idS symS idT symT) ge_max.
apply/andP; split; apply: hom_operator_norm_least; try exact: ler01.
- move=> v; rewrite hom_compE mul1r.
  apply: le_trans (allard_projector_nonexpansion idS symS v).1.
  exact: (allard_projector_nonexpansion idT symT (P z.2 v)).2.
- move=> v; rewrite hom_compE mul1r.
  apply: le_trans (allard_projector_nonexpansion idS symS v).2.
  exact: (allard_projector_nonexpansion idT symT (orthogonal_projector_perp (P z.2) v)).1.
Qed.

Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation rho W := (measure_with_density W (real_total_integrand w)).

Definition allard_6_3_local_tilt_measure := measure_pushforward pi (rho ambient).

Lemma allard_6_3_local_tilt_measureE B :
  allard_6_3_local_tilt_measure B = allard_tilt_integral V T B.
Proof. exact: (measure_with_density_laws ambient _ (pi @^-1` B)). Qed.

Theorem allard_6_3_local_tilt_measure_laws : allard_local_varifold V ->
  is_measure allard_6_3_local_tilt_measure /\
  forall B, closed B -> measure_measurable allard_6_3_local_tilt_measure B.
Proof.
move=> is_V.
have measure_ambient := measure_pushforward_is_measure (set_val : L -> GB) is_V.1.
have w0 z := (andP (allard_6_3_tilt_weight_range z)).1.
have ae := @continuous_radon_density_nonnegative R GB ambient measure_ambient w w0.
split.
- exact: (measure_pushforward_is_measure pi (measure_with_density_is_measure measure_ambient ae)).
- move=> B closed_B; apply: pushforward_measurable_from_preimage.
  apply: (measure_with_density_measurable measure_ambient ae).
  apply: (allard_ambient_closed_measurable is_V).
  exact: (@preimage_closed GB X pi B (fun z _ => @grassmann_bundle_point_continuous R n k z) closed_B).
Qed.

Theorem allard_6_3_local_tilt_compact_cut (K B : set X) :
  allard_local_varifold V -> compact K -> K `<=` U -> closed B -> B `<=` K ->
  allard_6_3_local_tilt_measure B = rho (allard_local_base_cut V K) (pi @^-1` B).
Proof.
move=> is_V compact_K K_U closed_B B_K.
rewrite /allard_6_3_local_tilt_measure /measure_pushforward.
have pre : pi @^-1` B `<=` pi @^-1` K by move=> z Bz; exact: B_K.
exact: esym (@allard_local_base_cut_density_agreement R n k U V K (pi @^-1` B)
  (real_total_integrand w) is_V compact_K K_U pre).
Qed.

End CompactnessPlaneTilt.
