(** Kolasiński, Lemmas 9.11, 9.14 and 9.22. The matching estimate
    uses the cylinder of radius s with the tangent field of the
    twice-scale comparison, as in the definition of psi(2s). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology MetricSubsetBackground CoveringFamilyUP
  MeasureUP MeasureDensity MeasureSubsetIntegral MeasureBoundGraphEquivalence
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry DecayExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingLocalPsi.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation proj S := (set_val (S : GA) : Hom (E n) (E n)).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)) (s : R).
Variables (U K : set (X n)) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variable P : X m -> GA.
Local Notation C := (@mk2_closed_cylinder R n m T (0:X n) s s).
Local Notation A := (@metric_open_ball R (X m) 0 (8*s)).
Local Notation Vc := (@allard_local_base_cut R n m U V K).
Local Notation onorm := (@euclidean_operator_norm R n n).
Local Notation tilt := (fun z : GB => (onorm (proj z.2-proj (P (p z.1))))^+2).

Theorem mk2_9_22_local_psi_twice_scale :
  0 < s -> mk2_8_2_projections T p q -> allard_local_varifold V -> compact K -> K `<=` U -> C `<=` K ->
  @mk2_9_8_psi R m l U T (0:X n) s V p A P =
  @mk2_9_8_normalised_excess R s m (measure_subset_upper_integral Vc (pi @^-1` C) (real_total_integrand tilt)).
Proof.
move=> s0 frame is_V compact_K K_U C_K.
have projected z : C z -> A (p z).
  move=> Cz.
  have norm_p := (mk2_8_2_projections_norms frame z).1.
  have near : N m (p z) <= s by move: Cz; rewrite /mk2_closed_cylinder /mkset subr0 norm_p; case.
  rewrite /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN.
  apply: le_lt_trans near _.
  by rewrite -[s in s < _]mul1r ltr_pM2r ?ltr1n.
have graph_cyl : @mk2_9_8_graph_cylinder R m l U T (0:X n) s p A = C.
  apply/seteqP; split=> z; first by move=> [[_ Cz] _].
  by move=> Cz; split; [split; first exact: K_U z (C_K z Cz)|exact: projected z Cz].
have included : pi @^-1` C `<=` pi @^-1` K by move=> z Cz; exact: C_K _ Cz.
have same_measure := @allard_local_base_cut_density_agreement R n m U V K (pi @^-1` C)
  (real_total_integrand tilt) is_V compact_K K_U included.
rewrite !measure_with_density_laws in same_measure.
rewrite /mk2_9_8_psi graph_cyl same_measure /measure_subset_upper_integral.
congr (@mk2_9_8_normalised_excess R s m _).
apply: measure_upper_integral_graph_equivalent=> z a.
case: (pselect ((pi @^-1` C) z))=> on_cyl.
- rewrite !(partial_function_zero_extension_on _ _ _ on_cyl) !real_total_integrand_graph.
  have opposite : proj (P (p z.1))-proj z.2 = -(proj z.2-proj (P (p z.1))) by rewrite opprB.
  by rewrite opposite /onorm (hom_operator_norm_opp (IP n) (IP n) (@coordinate_basisP R n)).
by rewrite !(partial_function_zero_extension_off _ _ _ on_cyl).
Qed.

End DecayMatchingLocalPsi.
