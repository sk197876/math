(** Allard (1972), 5.1(1), pp. 443–445, and 4.12(1), p. 442.
    Allard's proof of 5.1(1) begins with "Assume a = 0". The
    centred varifold is the image of V under (x, S) |-> (x - a, S).
    Its weight, its first variation, its total variation and the
    polar field of 4.3(2) are the images of those of V under the
    translation x |-> x - a. Integrals over the two varifolds
    correspond. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerProductUP Bilinear Hom TensorUP HilbertFormCompactness NormMetricScaleContinuity
  MetricClosedBalls MeasureUP MeasureBasic MeasurePushforward MeasureSupportUP MeasureSupport
  RadonMeasureUP RadonProperPushforward MeasureIntegralUP MeasurableFunctionUP
  MeasurableGraphEquivalence PushforwardIntegral PushforwardMeasurabilityTransfer
  RadonWeightedPushforwardIntegral PartialFunctionUP PartialFunctionBasic
  SummableRealFunctionUP HomeomorphismUP EquivariantPushforward ProperMapUP
  NormRegularity NormRegularityOperations NormDifferentialUP NormDifferentialChain NormClassOneUP
  NormOpenDomainLaws.
From Allard Require Import AllardGrassmann AllardVarifolds AllardVarifoldScalings
  AllardFirstVariation AllardFirstVariationFunctional AllardFirstVariationAffineAction
  AllardWeakTopology AllardRadialStieltjesIdentity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** A measure and its image under an injective map have
    corresponding integrals. *)
Lemma allard_injective_pushforward_integral (R : realType) (Y Z : choiceType)
    (mu : set Y -> \bar R) (u : Y -> Z) (f : Z -> R) (c : \bar R) :
  is_measure mu -> injective u ->
  is_measure_integral (measure_pushforward u mu) (real_total_integrand f) c <->
  is_measure_integral mu (real_total_integrand (fun y => f (u y))) c.
Proof.
move=> measure_mu injective_u; split=> integral.
- have measurable := measurable_function_pushforward_precompose injective_u integral.1.
  have measurable' : is_measure_measurable_function mu (real_total_integrand (fun y => f (u y))).
    apply: (measurable_function_graph_equivalent _ measurable)=> y v.
    change (partial_function_graph (real_total_integrand f) (u y) v <->
      partial_function_graph (real_total_integrand (fun y => f (u y))) y v).
    by rewrite !real_total_integrand_graph.
  exact: (real_total_pushforward_integral_iff measure_mu measurable' c).2 integral.
- exact: (real_total_pushforward_integral_iff measure_mu integral.1 c).1 integral.
Qed.

(** Measurability passes to the image of a measure under a
    bijection. *)
Lemma allard_bijective_pushforward_measurable (R : realType) (Y Z : choiceType)
    (mu : set Y -> \bar R) (u : Y -> Z) (h : Z -> Y) (f : Z -> R) :
  cancel u h -> cancel h u ->
  is_measure_measurable_function mu (real_total_integrand (fun y => f (u y))) ->
  is_measure_measurable_function (measure_pushforward u mu) (real_total_integrand f).
Proof.
move=> uh hu measurable.
have same : measure_pushforward h (measure_pushforward u mu) = mu.
  apply: funext=> A; rewrite /measure_pushforward; congr mu.
  by apply/seteqP; split=> y /=; rewrite uh.
rewrite -same in measurable.
have transferred := measurable_function_pushforward_precompose (can_inj hu) measurable.
apply: (measurable_function_graph_equivalent _ transferred)=> z v.
change (partial_function_graph (real_total_integrand (fun y => f (u y))) (h z) v <->
  partial_function_graph (real_total_integrand f) z v).
by rewrite !real_total_integrand_graph hu.
Qed.

Section AllardRadialTranslation.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation dvi := (@simplified_first_variation_integrand R n k).
Local Notation ident := (hom_of_linear (linear_id E)).
Variable a : E.

(** Source for [allard_point_shift]: the translation x |-> x - a which
    makes a the origin in the proof of Allard 5.1(1), p. 444.
    Definition. *)
Definition allard_point_shift (x : X) : X := (x - a : E).

(** Source for [allard_bundle_shift]: the map (x, S) |-> (x - a, S) on
    G_k(R^n), Allard 3.2(2), p. 430. Definition. *)
Definition allard_bundle_shift (z : GB) : GB := (allard_point_shift z.1, z.2).

(** Source for [allard_centred_varifold]: the translated varifold
    tau_{-a #} V of Allard 3.2(2) and 4.12(1), as the image measure.
    Definition. *)
Definition allard_centred_varifold (V : set GB -> \bar R) : set GB -> \bar R :=
  measure_pushforward allard_bundle_shift V.

Local Notation shift := allard_point_shift.
Local Notation unshift := (fun x : X => (x + a : E) : X).
Local Notation bshift := allard_bundle_shift.
Local Notation bunshift := (fun z : GB => (unshift z.1, z.2) : GB).
Local Notation centred := allard_centred_varifold.

Lemma allard_point_shiftK : cancel shift (fun x : X => unshift x).
Proof. by move=> x; rewrite /allard_point_shift subrK. Qed.

Lemma allard_point_unshiftK : cancel (fun x : X => unshift x) shift.
Proof. by move=> x; rewrite /allard_point_shift addrK. Qed.

Lemma allard_point_shift_distance (x y : X) : mdist (shift x) (shift y) = mdist x y.
Proof.
by rewrite !inner_metric_distanceE /allard_point_shift opprB addrA subrK.
Qed.

Lemma allard_point_shift_homeomorphism :
  is_homeomorphism_with_inverse shift (fun x : X => unshift x).
Proof.
constructor.
- apply: (@metric_fixed_lipschitz_continuous R X X shift 1 ler01)=> x y.
  by rewrite allard_point_shift_distance mul1r.
- apply: (@metric_fixed_lipschitz_continuous R X X (fun x : X => unshift x) 1 ler01)=> x y.
  by rewrite !inner_metric_distanceE opprD addrACA subrr addr0 mul1r.
- exact: allard_point_shiftK.
- exact: allard_point_unshiftK.
Qed.

Lemma allard_bundle_shift_homeomorphism :
  is_homeomorphism_with_inverse bshift bunshift.
Proof.
constructor.
- apply: (@metric_fixed_lipschitz_continuous R GB GB bshift 1 ler01)=> z w.
  by rewrite mul1r !grassmann_bundle_distanceE /= allard_point_shift_distance.
- apply: (@metric_fixed_lipschitz_continuous R GB GB bunshift 1 ler01)=> z w.
  rewrite mul1r !grassmann_bundle_distanceE /=.
  by rewrite !inner_metric_distanceE opprD addrACA subrr addr0.
- by move=> [x S]; rewrite /allard_bundle_shift /= allard_point_shiftK.
- by move=> [x S]; rewrite /allard_bundle_shift /= allard_point_unshiftK.
Qed.

Lemma allard_bundle_shift_injective : injective bshift.
Proof. exact: can_inj (homeomorphism_left_inverse allard_bundle_shift_homeomorphism). Qed.

Lemma allard_point_shift_injective : injective shift.
Proof. exact: can_inj allard_point_shiftK. Qed.

(** Source for [allard_centred_varifold_is_varifold]: Allard 3.2(2),
    p. 430: tau_{-a #} V is a varifold. Supporting lemma. *)
Lemma allard_centred_varifold_is_varifold (V : set GB -> \bar R) :
  is_varifold V -> is_varifold (centred V).
Proof.
move=> is_V; split.
- exact: measure_pushforward_is_measure (varifold_measure is_V).
- apply: (@proper_continuous_radon_pushforward R GB GB V (varifold_measure is_V)
    (varifold_radon is_V) bshift (@metric_hausdorff R GB)
    (@grassmann_bundle_locally_compact R n k)).
  + exact: homeomorphism_continuous allard_bundle_shift_homeomorphism.
  + exact: homeomorphism_with_inverse_proper allard_bundle_shift_homeomorphism.
Qed.

(** Source for [allard_centred_varifold_weight]: Allard 3.2(2), p. 430:
    ||tau_{-a #} V|| = tau_{-a #} ||V||. Supporting lemma. *)
Lemma allard_centred_varifold_weight (V : set GB -> \bar R) :
  varifold_weight (centred V) = measure_pushforward shift (varifold_weight V).
Proof. by []. Qed.

(** Source for [allard_centred_varifold_integral]: Allard 3.2(2), p. 430:
    int f d(tau_{-a #} V) = int f(x - a, S) dV(x, S), for every real
    integrand. Supporting lemma. *)
Lemma allard_centred_varifold_integral (V : set GB -> \bar R) (f : GB -> R) (c : \bar R) :
  is_varifold V ->
  is_measure_integral (centred V) (real_total_integrand f) c <->
  is_measure_integral V (real_total_integrand (fun z => f (bshift z))) c.
Proof.
move=> is_V.
exact: allard_injective_pushforward_integral (varifold_measure is_V)
  allard_bundle_shift_injective.
Qed.

(** Source for [allard_shift_test_field]: a test field composed with the
    translation is a test field, with the composed differential, Allard
    4.12(1), p. 442. Supporting lemma. *)
Lemma allard_shift_test_field (b : E) (G : set X) (g : E -> E) (Dg : E -> Hom E E) :
  first_variation_admissible G g Dg ->
  first_variation_admissible ((fun x : X => (x + b : E) : X) @^-1` G)
    (fun x => g (x + b)) (fun x => Dg (x + b)).
Proof.
move=> admissible.
have class_one := @varifold_translation_class_one R n b.
have homeomorphism := @varifold_translation_homeomorphism R n b.
have interior x : setT x -> norm_domain_interior N setT x.
  by move=> _; exact: norm_full_domain_interior.
have smooth : norm_class_all_orders hN hN setT (fun x : E => x + b).
  move=> j; apply: (@norm_class_add R E E N N hN hN setT (fun x : E => ident x)
    (fun _ : E => b) j).
  - apply: (@norm_class_linear R E E N N hN hN setT ident j interior).
    exists 1; split; first exact: ler01.
    by move=> v; rewrite mul1r.
  - exact: (@norm_class_constant R E E N N hN hN setT b j interior).
have differential x : has_norm_differential N N setT (fun y : E => y + b) x ident.
  exact: (norm_class_one_differential class_one I).
have pullback := first_variation_pullback_admissible smooth differential
  (homeomorphism_continuous homeomorphism) (homeomorphism_with_inverse_proper homeomorphism)
  admissible.
have chain : (fun x => hom_comp (Dg (x + b)) ident) = (fun x => Dg (x + b)).
  by apply: funext=> x; apply: hom_ext=> v; rewrite hom_compE.
by rewrite chain in pullback.
Qed.

(** Source for [allard_shift_plain_test_field]: a test field composed
    with a translation is a test field, Allard 2.5, p. 423. Supporting
    lemma. *)
Lemma allard_shift_plain_test_field (b : E) (g : E -> E) (Dg : E -> Hom E E) :
  is_first_variation_test_field setT g Dg ->
  is_first_variation_test_field setT (fun x => g (x + b)) (fun x => Dg (x + b)).
Proof.
move=> test_g.
have class_one := @varifold_translation_class_one R n b.
have homeomorphism := @varifold_translation_homeomorphism R n b.
have interior x : setT x -> norm_domain_interior N setT x.
  by move=> _; exact: norm_full_domain_interior.
have smooth : norm_class_all_orders hN hN setT (fun x : E => x + b).
  move=> j; apply: (@norm_class_add R E E N N hN hN setT (fun x : E => ident x)
    (fun _ : E => b) j).
  - apply: (@norm_class_linear R E E N N hN hN setT ident j interior).
    exists 1; split; first exact: ler01.
    by move=> v; rewrite mul1r.
  - exact: (@norm_class_constant R E E N N hN hN setT b j interior).
have differential x : has_norm_differential N N setT (fun y : E => y + b) x ident.
  exact: (norm_class_one_differential class_one I).
have dom : (fun x : E => setT x /\ setT (x + b)) = setT by apply/seteqP; split=> x _.
pose S := closure [set y : X | g y <> (0 : E)].
apply: (@test_field_intro R n _ _ ((fun x : X => (x + b : E) : X) @^-1` S)).
- move=> j.
  have h := @norm_class_composition R E E E N N N hN hN hN
    setT setT (fun x : E => x + b) g j (smooth j) (first_variation_test_smooth test_g j).
  by rewrite dom in h.
- move=> x.
  have h := @norm_differential_chain R E E E N N N hN hN hN
    setT setT (fun x : E => x + b) g x ident (Dg (x + b))
    (differential x) (test_field_differential test_g (x + b)).
  rewrite dom in h.
  have chain : hom_comp (Dg (x + b)) ident = Dg (x + b).
    by apply: hom_ext=> v; rewrite hom_compE.
  by rewrite chain in h.
- have proper := homeomorphism_with_inverse_proper homeomorphism.
  have compact_S : compact S := test_field_support_compact test_g.
  exact: (proper S compact_S).
- move=> x outside.
  exact (@test_field_zero_off_support R n g (x + b) outside).
Qed.

(** Source for [allard_centred_first_variation]: Allard 4.12(1), p. 442,
    for translations: delta(tau_{-a #} V)(g) = delta V(g o tau_{-a}).
    Supporting lemma. *)
Lemma allard_centred_first_variation (V : set GB -> \bar R) (g : E -> E) (Dg : E -> Hom E E) :
  is_varifold V -> is_first_variation_test_field setT g Dg ->
  first_variation (centred V) Dg = first_variation V (fun x => Dg (shift x)).
Proof.
move=> is_V test_g.
have integral := first_variation_integral (allard_centred_varifold_is_varifold is_V) test_g.
have transported := (allard_centred_varifold_integral _ _ is_V).1 integral.
by rewrite {2}/first_variation (radon_valueP transported).
Qed.

Local Notation values V G := [set c | exists g Dg,
  first_variation_admissible G g Dg /\ c = (first_variation V Dg)%:E].

Lemma allard_centred_open_mass (V : set GB -> \bar R) (G : set X) :
  is_varifold V ->
  first_variation_open_mass (centred V) G = first_variation_open_mass V (shift @^-1` G).
Proof.
move=> is_V; rewrite /first_variation_open_mass; congr ereal_sup.
apply/seteqP; split=> c.
- move=> [g [Dg [admissible ->]]].
  have [test_g _ _] := admissible.
  exists (fun x => g (shift x)), (fun x => Dg (shift x)); split.
  + exact: (allard_shift_test_field (-a) admissible).
  + by rewrite (allard_centred_first_variation is_V test_g).
- move=> [g [Dg [admissible ->]]].
  have moved := allard_shift_test_field a admissible.
  have preimage : (fun x : X => (x + a : E) : X) @^-1` (shift @^-1` G) = G.
    by apply/seteqP; split=> x /=; rewrite allard_point_unshiftK.
  rewrite preimage in moved.
  exists (fun x => g (x + a)), (fun x => Dg (x + a)); split=> //.
  have [test_moved _ _] := moved.
  rewrite (allard_centred_first_variation is_V test_moved).
  congr (_%:E); congr (first_variation V _).
  by apply: funext=> x; rewrite allard_point_shiftK.
Qed.

(** Source for [allard_centred_total_variation]: Allard 4.12(1), p. 442,
    for translations: ||delta(tau_{-a #} V)|| = tau_{-a #} ||delta V||.
    Supporting lemma. *)
Lemma allard_centred_total_variation (V : set GB -> \bar R) :
  is_varifold V ->
  total_first_variation (centred V) = measure_pushforward shift (total_first_variation V).
Proof.
move=> is_V; apply: funext=> A.
have homeomorphism := allard_point_shift_homeomorphism.
have open_map := homeomorphism_with_inverse_open_map homeomorphism.
rewrite /total_first_variation /measure_pushforward; congr ereal_inf.
apply/seteqP; split=> c.
- move=> [G [open_G A_G ->]].
  exists (shift @^-1` G); split.
  + by move/continuousP: (homeomorphism_continuous homeomorphism); apply.
  + by move=> x hx; exact: A_G.
  + exact: allard_centred_open_mass.
- move=> [G [open_G A_G ->]].
  exists (shift @` G); split.
  + exact: open_map G open_G.
  + move=> y hy; exists (unshift y); last exact: allard_point_unshiftK.
    by apply: A_G; rewrite /preimage /= allard_point_unshiftK.
  + rewrite allard_centred_open_mass //; congr first_variation_open_mass.
    apply/seteqP; split=> x.
    * by move=> hx; exists x.
    * by move=> [y hy /allard_point_shift_injective <-].
Qed.

Lemma allard_centred_total_variation_radon (V : set GB -> \bar R) :
  is_varifold V -> is_radon_measure (total_first_variation V) ->
  is_radon_measure (total_first_variation (centred V)).
Proof.
move=> is_V radon; rewrite allard_centred_total_variation //.
apply: (@proper_continuous_radon_pushforward R X X _ (total_first_variation_is_measure is_V)
  radon shift (@euclidean_metric_hausdorff R n) (@euclidean_metric_locally_compact R n)).
- exact: homeomorphism_continuous allard_point_shift_homeomorphism.
- exact: homeomorphism_with_inverse_proper allard_point_shift_homeomorphism.
Qed.

(** Source for [allard_centred_total_variation_integral]: integrals over
    ||delta(tau_{-a #} V)|| and ||delta V|| correspond. Supporting
    lemma. *)
Lemma allard_centred_total_variation_integral (V : set GB -> \bar R) (f : X -> R) (c : \bar R) :
  is_varifold V ->
  is_measure_integral (total_first_variation (centred V)) (real_total_integrand f) c <->
  is_measure_integral (total_first_variation V) (real_total_integrand (fun x => f (shift x))) c.
Proof.
move=> is_V; rewrite allard_centred_total_variation //.
exact: allard_injective_pushforward_integral (total_first_variation_is_measure is_V)
  allard_point_shift_injective.
Qed.

(** Source for [allard_centred_polar_representation]: Allard 4.3(2),
    p. 435, transported by the translation: if eta represents delta V,
    then eta(x + a) represents delta(tau_{-a #} V). Supporting lemma. *)
Lemma allard_centred_polar_representation (V : set GB -> \bar R) (eta : E -> E) :
  is_varifold V -> (forall x, N (eta x) <= 1) ->
  (forall v, is_measure_measurable_function (total_first_variation V)
    (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))) ->
  allard_radial_polar_representation V eta ->
  [ /\ forall x, N (eta (x + a)) <= 1,
    (forall v, is_measure_measurable_function (total_first_variation (centred V))
      (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta (x + a))))) &
    allard_radial_polar_representation (centred V) (fun x => eta (x + a)) ].
Proof.
move=> is_V bound measurable represents; split.
- exact: (fun x => bound (x+a)).
- move=> v; rewrite allard_centred_total_variation //.
  apply: (allard_bijective_pushforward_measurable (h := fun x : X => unshift x)
    allard_point_shiftK allard_point_unshiftK).
  have same : (fun y : X => @euclidean_inner_product R n v (eta (shift y + a))) =
      (fun y : X => @euclidean_inner_product R n v (eta y)).
    by apply: funext=> y; rewrite allard_point_shiftK.
  by rewrite same; exact: measurable.
- move=> g Dg test_g.
  have test_shift := allard_shift_plain_test_field (-a) test_g.
  have integral := represents _ _ test_shift.
  apply/(allard_centred_total_variation_integral _ _ is_V).
  rewrite (allard_centred_first_variation is_V test_g).
  have same : (fun x : X => @euclidean_inner_product R n (g (shift x)) (eta (shift x + a))) =
      (fun x : X => @euclidean_inner_product R n (g (x + - a)) (eta x)).
    by apply: funext=> x; rewrite allard_point_shiftK.
  by rewrite same.
Qed.

End AllardRadialTranslation.
