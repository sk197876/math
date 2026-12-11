(** Federer (1969), 5.2.3, p. 534: the signed mixed
    energy is linear in each field on the domains of the
    corresponding finite integrals. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Bilinear SymmetricForms PartialFunctionUP PartialNormedArithmetic
  ExtendedRealOrderTopology PartialExtendedArithmetic MeasureUpperIntegralScale
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAddition
  MeasureIntegralGraphEquivalence MeasureIntegralScaleLaw MeasureIntegralAlmostEquality
  MeasureDensityNullSets MeasurableFunctionUP PartialFunctionBasic
  EllipticSystemForms EllipticPartialEnergy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PartialEnergyLinearity.
Variable R : realType.
Variable X : choiceType.
Variable V : lmodType R.
Variable A : X -> S_m V R^o 2.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variables f g h : partial_function X V.
Local Notation E := (elliptic_partial_energy_integrand A).
Local Notation I := (fun p q (a : R) => is_measure_integral mu (E p q) a%:E).

(** Source for [elliptic_partial_energy_add]: additivity
    in the first field of the symmetric bilinear energy B
    of Federer 5.2.3, p. 534. *)
Lemma elliptic_partial_energy_add (a b : R) :
  I f h a -> I g h b -> I (partial_vector_add f g) h (a+b).
Proof.
move=> hf hg.
have hI := @measure_integral_add R X mu hm _ _ _ _ (a+b)%:E hf hg erefl.
apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hI)=> x z.
split.
- move=> hz.
  have [a0 [b0 [ha [hb hab]]]] := (@partial_extended_function_add_graph R X (E f h) (E g h) x z).1 hz.
  have [u [p [hu [hp ha0]]]] := (@elliptic_partial_energy_integrand_graph R X V A f h x a0).1 ha.
  have [v [q [hv [hq hb0]]]] := (@elliptic_partial_energy_integrand_graph R X V A g h x b0).1 hb.
  have he : q=p := partial_function_single_valued hq hp.
  subst q a0 b0.
  apply/elliptic_partial_energy_integrand_graph.
  exists (u+v),p; split.
  + apply/partial_vector_add_graph; by exists u,v.
  split=> //.
  have hz0 : (elliptic_form_value (A x) u p+elliptic_form_value (A x) v p)%:E = z
    by case: hab.
  by rewrite (bilDl (elliptic_form_symmetric_bilinear (A x)).1).
move=> hz.
have [w [p [hw [hp <-]]]] := (@elliptic_partial_energy_integrand_graph R X V A
  (partial_vector_add f g) h x z).1 hz.
have [u [v [hu [hv ->]]]] := (partial_vector_add_graph f g x w).1 hw.
apply/partial_extended_function_add_graph.
exists (elliptic_form_value (A x) u p)%:E,(elliptic_form_value (A x) v p)%:E; split.
- apply/elliptic_partial_energy_integrand_graph; by exists u,p.
split.
- apply/elliptic_partial_energy_integrand_graph; by exists v,p.
by rewrite (bilDl (elliptic_form_symmetric_bilinear (A x)).1).
Qed.

(** Source for [elliptic_partial_energy_scale]: homogeneity
    in the first field of B in Federer 5.2.3, p. 534.
    The scalar zero preserves the source domain. *)
Lemma elliptic_partial_energy_scale (c a : R) :
  I f h a -> I (partial_vector_scale c f) h (c*a).
Proof.
move=> ha; case: (eqVneq c 0)=> [->|hc].
- rewrite mul0r.
  apply: (@measure_integral_almost_equal R X mu hm _ _ 0 (measure_extended_zero_integral hm)).
  apply: (measure_almost_everywhere_mono hm _ (measurable_function_domain ha.1)).
  move=> x [z hz].
  have [u [v [hu [hv _]]]] := (@elliptic_partial_energy_integrand_graph R X V A f h x z).1 hz.
  exists 0%E; split; first by [].
  apply/elliptic_partial_energy_integrand_graph.
  exists (0:V),v; split.
  - apply/partial_vector_scale_graph; exists u; by rewrite scale0r.
  split=> //; by rewrite (bil0l (elliptic_form_symmetric_bilinear (A x)).1).
have hI := @measure_integral_nonzero_scale R X mu hm c _ a%:E hc ha.
rewrite -EFinM in hI.
apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hI)=> x z.
rewrite elliptic_partial_energy_integrand_graph.
split.
- move=> [y [hy hz]].
  have [u [v [hu [hv he]]]] := (@elliptic_partial_energy_integrand_graph R X V A f h x y).1 hy.
  exists (c*:u),v; split; first by apply/partial_vector_scale_graph; exists u.
  split=> //.
  rewrite (bilZl (elliptic_form_symmetric_bilinear (A x)).1).
  by move: hz; rewrite -he -EFinM.
move=> [w [v [hw [hv <-]]]].
have [u [hu ->]] := (partial_vector_scale_graph c f x w).1 hw.
exists (elliptic_form_value (A x) u v)%:E; split.
- apply/elliptic_partial_energy_integrand_graph; by exists u,v.
by rewrite (bilZl (elliptic_form_symmetric_bilinear (A x)).1) -EFinM.
Qed.
End PartialEnergyLinearity.
