(** Allard (1972), proof of 6.1, p. 457. Upper integrals over subsets of
    the real line used to choose the level t in the proof of 6.1: the
    invariance of upper integrals under a measure preserving involution
    (Federer 2.4.18), its consequence for the reflection τ ↦ −τ of the
    Lebesgue measure L^1, monotonicity, positive homogeneity and finite
    subadditivity of the upper integral over a subset (Federer 2.4.2,
    2.4.10), the value c (b − a) for a constant c on {τ : a < τ < b}, and the
    averaged-function argument of the blueprint: if Γ is a nonnegative sum
    of functions with ∫^* Γ dL^1 < K (b − a) over {τ : a < τ < b}, then
    Γ(t) ≤ K for some t with a < t < b outside a given L^1 null set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology cardinality.
From Federer Require Import ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialFunctionPostcomposition PartialFunctionPrecomposition PartialZeroExtension
  PartialExtendedArithmetic PartialExtendedOrderLoci ExtendedRealPartial
  MeasureUP MeasureBasic MeasureSplit MeasureAlmostUP MeasureFiniteClosure MeasurePushforward
  MeasureStepFunctionUP MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureBoundGraphEquivalence MeasureSubsetIntegral
  MeasureUpperIntegralMonotone MeasureUpperIntegralScale MeasureUpperIntegralSubadditive
  MeasureUpperIntegralNonnegative MeasureIntegralBoundsOrder MeasureNonnegativeThresholdBound
  MeasureStepIntegralIdentification CharacteristicFunctionUP MeasureCharacteristicRegular
  RegularMeasureUP BorelRegularMeasureUP PushforwardMeasurabilityTransfer ZeroUpperIntegral
  RealMetricBackground LebesgueScalarMeasure ScalarIntervalIsometryIntegral
  EuclideanLebesgueBoxes LebesgueIntervalCharacteristics MeasureRestriction
  RestrictedUpperIntegral SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section UpperIntegralInvolution.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis hm : is_measure mu.
Variable p : X -> X.
Hypothesis p_involutive : involutive p.
Hypothesis p_preserves : measure_pushforward p mu = mu.

Local Lemma involution_preimage_measure (A : set X) : mu (p @^-1` A) = mu A.
Proof. by rewrite -[in RHS]p_preserves. Qed.

Local Lemma involution_upper_step_values (f : partial_function X (extended_real_line R)) a :
  measure_upper_step_values mu f a ->
  measure_upper_step_values mu (partial_function_precompose p f) a.
Proof.
move=> [u [[step ae] int]].
have values : (fun y : R => y%:E * mu (partial_function_preimage
      (partial_function_precompose p u) [set y])) =
    (fun y : R => y%:E * mu (partial_function_preimage u [set y])).
  by apply: funext=> y; rewrite partial_function_precompose_preimage
    involution_preimage_measure.
exists (partial_function_precompose p u); split; first split.
- split.
  + apply: measurable_function_pushforward_precompose; first exact: inv_inj.
    by rewrite p_preserves; exact: step_function_measurable step.
  + apply: sub_countable (step_function_countable_range step).
    by apply: subset_card_le=> y [x hx]; exists (p x).
  + have [z hz] := step_function_sum_defined step.
    by exists z; rewrite /is_measure_step_integral values.
- rewrite /measure_almost_everywhere.
  by rewrite -[in RHS]ae -(involution_preimage_measure (~` partial_step_upper_locus u f)).
- by rewrite /is_measure_step_integral values.
Qed.

(** Source for [measure_upper_integral_involution]: Federer 2.4.18,
    pp. 90–91, for a measure preserving involution p: the upper integral
    of f ∘ p equals that of f. Supporting lemma. *)
Lemma measure_upper_integral_involution (f : partial_function X (extended_real_line R)) :
  measure_upper_integral mu (partial_function_precompose p f) = measure_upper_integral mu f.
Proof.
have same : measure_upper_step_values mu (partial_function_precompose p f) =
    measure_upper_step_values mu f.
  apply/seteqP; split=> a; last exact: involution_upper_step_values.
  have twice x y : partial_function_graph
      (partial_function_precompose p (partial_function_precompose p f)) x y <->
    partial_function_graph f x y by rewrite /= p_involutive.
  have [twiceE _] := measure_step_value_families_graph_equivalent mu twice.
  by move=> /involution_upper_step_values; rewrite twiceE.
apply: (@measure_upper_integral_unique R X mu f).
- have h := measure_upper_integral_specification mu (partial_function_precompose p f).
  by rewrite /is_measure_upper_integral same in h.
- exact: measure_upper_integral_specification.
Qed.

End UpperIntegralInvolution.

Section SubsetUpperIntegral.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis hm : is_measure mu.
Local Notation UI A g :=
  (measure_subset_upper_integral mu A (partial_function_total (g : X -> extended_real_line R))).

(** Source for [allard_cut]: the function g_A of Federer 2.4.10, p. 85,
    for a total function g with values in the extended real line.
    Definition. *)
Definition allard_cut (A : set X) (g : X -> \bar R) (x : X) : \bar R :=
  if `[< A x >] then g x else 0.

(** Source for [allard_zero_extension_totalE]: the graph of g_A for a total
    function g, Federer 2.4.10, p. 85. Supporting lemma. *)
Lemma allard_zero_extension_totalE (A : set X) (g : X -> \bar R) x y :
  partial_function_graph (partial_function_zero_extension (0 : extended_real_line R) A
    (partial_function_total (g : X -> extended_real_line R))) x y = (allard_cut A g x = y).
Proof.
apply: propext; rewrite partial_function_zero_extension_graph /= /allard_cut.
case: (asboolP (A x))=> hx; split.
- by move=> [[_ ->]|[]].
- by move=> <-; left.
- by move=> [[]|[_ ->]].
- by move=> <-; right.
Qed.

(** Source for [allard_subset_upper_cut]: ∫^*_A g dμ = ∫^* g_A dμ, Federer
    2.4.10, p. 85. Supporting lemma. *)
Lemma allard_subset_upper_cut (A : set X) (g : X -> \bar R) :
  UI A g = measure_upper_integral mu
    (partial_function_total (allard_cut A g : X -> extended_real_line R)).
Proof.
apply: measure_upper_integral_graph_equivalent=> x y.
rewrite partial_function_zero_extension_graph /= /allard_cut.
case: (asboolP (A x))=> hx; split.
- by move=> [[_ ->]|[]].
- by move=> <-; left.
- by move=> [[]|[_ ->]].
- by move=> <-; right.
Qed.

(** Source for [allard_subset_upper_mono]: ∫^*_A g ≤ ∫^*_A h if g ≤ h on
    A, Federer 2.4.2, p. 81. Supporting lemma. *)
Lemma allard_subset_upper_mono (A : set X) (g h : X -> \bar R) :
  (forall x, A x -> g x <= h x) -> UI A g <= UI A h.
Proof.
move=> gh; rewrite !allard_subset_upper_cut.
apply: measure_upper_integral_monotone=> //.
rewrite /measure_almost_everywhere.
have -> : ~` partial_extended_le_locus
    (partial_function_total (allard_cut A g : X -> extended_real_line R))
    (partial_function_total (allard_cut A h : X -> extended_real_line R)) = set0.
  apply/seteqP; split=> x // hx; apply: hx.
  exists (allard_cut A g x), (allard_cut A h x); split=> //; split=> //.
  by rewrite /allard_cut; case: (asboolP (A x))=> // hA; exact: gh.
exact: measure_empty.
Qed.

(** Source for [allard_subset_upper_nonnegative]: ∫^*_A g ≥ 0 if g ≥ 0 on
    A, Federer 2.4.2, p. 81. Supporting lemma. *)
Lemma allard_subset_upper_nonnegative (A : set X) (g : X -> \bar R) :
  (forall x, A x -> 0 <= g x) -> 0 <= UI A g.
Proof.
move=> g0; rewrite allard_subset_upper_cut.
apply: measure_upper_integral_nonnegative=> //.
rewrite /measure_almost_everywhere.
have -> : ~` partial_extended_nonnegative_locus
    (partial_function_total (allard_cut A g : X -> extended_real_line R)) = set0.
  apply/seteqP; split=> x // hx; apply: hx.
  exists (allard_cut A g x); split=> //.
  by rewrite /allard_cut; case: (asboolP (A x))=> // hA; exact: g0.
exact: measure_empty.
Qed.

(** Source for [allard_subset_upper_scale]: ∫^*_A c g = c ∫^*_A g for
    c > 0, Federer 2.4.2, p. 81. Supporting lemma. *)
Lemma allard_subset_upper_scale (A : set X) (g : X -> \bar R) (c : R) :
  (0 < c)%R -> UI A (fun x => c%:E * g x) = c%:E * UI A g.
Proof.
move=> c0; rewrite !allard_subset_upper_cut -measure_upper_integral_positive_scale //.
apply: measure_upper_integral_graph_equivalent=> x y /=.
rewrite /allard_cut; case: (asboolP (A x))=> hx; split.
- by move=> <-; exists (g x).
- by move=> [z [<- <-]].
- by move=> <-; exists 0; rewrite mule0.
- by move=> [z [<- <-]]; rewrite mule0.
Qed.

(** Source for [allard_subset_upper_add]: ∫^*_A (g + h) ≤ ∫^*_A g +
    ∫^*_A h for nonnegative g, h with finite upper integrals, Federer 2.4.2,
    p. 81. Supporting lemma. *)
Lemma allard_subset_upper_add (A : set X) (g h : X -> \bar R) :
  (forall x, A x -> 0 <= g x) -> (forall x, A x -> 0 <= h x) ->
  UI A g < +oo -> UI A h < +oo -> UI A (fun x => g x + h x) <= UI A g + UI A h.
Proof.
move=> g0 h0 gfin hfin.
have gpos := allard_subset_upper_nonnegative g0.
have hpos := allard_subset_upper_nonnegative h0.
move: gpos hpos gfin hfin; rewrite !allard_subset_upper_cut=> gpos hpos gfin hfin.
set Ig := measure_upper_integral mu _ in gpos gfin *.
set Ih := measure_upper_integral mu _ in hpos hfin *.
have sum_def : extended_add Ig Ih = Some (Ig + Ih).
  by rewrite /extended_add ge0_adde_def // inE.
have bound := measure_upper_integral_subadditive hm sum_def (lte_add_pinfty gfin hfin).
apply: le_trans bound; rewrite le_eqVlt; apply/orP; left; apply/eqP.
apply: measure_upper_integral_graph_equivalent=> x y.
rewrite partial_extended_function_add_graph /= /allard_cut.
case: (asboolP (A x))=> hx; split.
- move=> <-; exists (g x), (h x); split=> //; split=> //.
  by rewrite /extended_add ge0_adde_def // inE; [exact: g0 | exact: h0].
- move=> [a [b [<- [<- ]]]].
  by rewrite /extended_add ge0_adde_def ?inE; [move=> -[] | exact: g0 | exact: h0].
- by move=> <-; exists 0, 0; split=> //; split=> //; rewrite /extended_add /= adde0.
- by move=> [a [b [<- [<- ]]]]; rewrite /extended_add /= adde0=> -[].
Qed.

(** Source for [allard_subset_upper_constant]: ∫^*_A c dμ = c μ(A) for a
    regular measure μ and c ≥ 0, Federer 2.4.5, p. 84. Supporting lemma. *)
Lemma allard_subset_upper_constant (A : set X) (c : R) :
  is_regular_measure mu -> (0 <= c)%R -> UI A (fun _ => c%:E) = c%:E * mu A.
Proof.
move=> regular c0.
pose chi (B : set X) (x : X) : real_line_metric R := if `[< B x >] then 1%R else 0%R.
have chiP B : is_characteristic_function B (chi B).
  by split=> x hx; rewrite /chi; case: (asboolP (B x)).
have chi_integral B : measure_upper_integral mu
    (partial_real_function_embed (partial_function_total (chi B))) = mu B.
  exact: regular_measure_characteristic_upper_integral (chiP B) regular.
rewrite allard_subset_upper_cut.
have [->|c_pos] := eqVneq c 0%R.
  rewrite mul0e -(measure_empty hm) -(chi_integral set0).
  apply: measure_upper_integral_graph_equivalent=> x y /=.
  rewrite /allard_cut /chi; case: (asboolP (A x)); case: (asboolP (set0 x))=> // _ _.
  - by split=> [<-|[z [<- <-]]]; [exists 0%R|].
  - by split=> [<-|[z [<- <-]]]; [exists 0%R|].
have c_gt0 : (0 < c)%R by rewrite lt_neqAle eq_sym c_pos.
rewrite -(chi_integral A) -measure_upper_integral_positive_scale //.
apply: measure_upper_integral_graph_equivalent=> x y /=.
rewrite /allard_cut /chi; case: (asboolP (A x))=> _; split.
- by move=> <-; exists 1%:E; split; [exists 1%R | rewrite mule1].
- by move=> [z [[w [<- <-]] <-]]; rewrite mule1.
- by move=> <-; exists 0%:E; split; [exists 0%R | rewrite mule0].
- by move=> [z [[w [<- <-]] <-]]; rewrite mule0.
Qed.

(** Source for [allard_subset_upper_sum]: ∫^*_A Σ_q g_q ≤ Σ_q ∫^*_A g_q for
    finitely many nonnegative g_q with finite upper integrals, Federer
    2.4.2, p. 81. Supporting lemma. *)
Lemma allard_subset_upper_sum (I : eqType) (A : set X) (s : seq I) (g : I -> X -> \bar R) :
  is_regular_measure mu -> (forall q x, q \in s -> A x -> 0 <= g q x) ->
  (forall q, q \in s -> UI A (g q) < +oo) ->
  UI A (fun x => \sum_(q <- s) g q x) <= \sum_(q <- s) UI A (g q).
Proof.
move=> regular; elim: s=> [|q s IH] g0 gfin.
  under eq_fun do rewrite big_nil.
  by rewrite big_nil allard_subset_upper_constant // mul0e.
have g0s i x : i \in s -> A x -> 0 <= g i x by move=> hi; apply: g0; rewrite inE hi orbT.
have gfins i : i \in s -> UI A (g i) < +oo by move=> hi; apply: gfin; rewrite inE hi orbT.
have IHs := IH g0s gfins.
under eq_fun do rewrite big_cons.
rewrite big_cons.
have sum0 x : A x -> 0 <= \sum_(i <- s) g i x.
  by move=> hx; rewrite big_seq; apply: sume_ge0=> i hi; exact: g0s.
have sum_fin : UI A (fun x => \sum_(i <- s) g i x) < +oo.
  apply: le_lt_trans IHs _; rewrite big_seq; apply: lte_sum_pinfty=> i hi; exact: gfins.
have gq0 x : A x -> 0 <= g q x by apply: g0; exact: mem_head.
have gqfin : UI A (g q) < +oo by apply: gfin; exact: mem_head.
apply: le_trans (allard_subset_upper_add gq0 sum0 gqfin sum_fin) _.
exact: leeD2l.
Qed.

(** Source for [allard_upper_total_mono]: ∫^* g ≤ ∫^* h if g ≤ h,
    Federer 2.4.2, p. 81. Supporting lemma. *)
Lemma allard_upper_total_mono (g h : X -> \bar R) :
  (forall x, g x <= h x) ->
  measure_upper_integral mu (partial_function_total (g : X -> extended_real_line R)) <=
  measure_upper_integral mu (partial_function_total (h : X -> extended_real_line R)).
Proof.
move=> gh; apply: measure_upper_integral_monotone=> //.
rewrite /measure_almost_everywhere -(measure_empty hm); congr mu.
apply/seteqP; split=> x // hx; apply: hx.
by exists (g x), (h x); split=> //; split=> //; exact: gh.
Qed.

(** Source for [allard_subset_upper_mono_set]: ∫^*_A g ≤ ∫^*_{A'} h if
    A ⊆ A', g ≤ h on A and h ≥ 0 on A', Federer 2.4.2 and 2.4.10.
    Supporting lemma. *)
Lemma allard_subset_upper_mono_set (A A' : set X) (g h : X -> \bar R) :
  A `<=` A' -> (forall x, A x -> g x <= h x) -> (forall x, A' x -> 0 <= h x) ->
  UI A g <= UI A' h.
Proof.
move=> AA' gh h0; rewrite !allard_subset_upper_cut; apply: allard_upper_total_mono=> x.
rewrite /allard_cut; case: (asboolP (A x))=> hx.
  by rewrite asboolT; [exact: gh | exact: AA'].
by case: (asboolP (A' x))=> // hx'; exact: h0.
Qed.

(** Source for [allard_subset_upper_real]: the upper integral of a real
    valued function regarded as a partial function with values in the
    extended real line, Federer 2.4.2. Supporting lemma. *)
Lemma allard_subset_upper_real (A : set X) (f : X -> R) :
  measure_subset_upper_integral mu A (real_total_integrand f) = UI A (fun x => (f x)%:E).
Proof.
apply: measure_upper_integral_graph_equivalent=> x y.
rewrite !partial_function_zero_extension_graph /=.
split=> [[[hx [r [<- <-]]]|[]]|[[hx <-]|[]]]; [by left | by right | | by right].
by left; split=> //; exists (f x).
Qed.

(** Source for [allard_subset_upper_restrict]: ∫^*_P g d(μ ⌞ D) ≤
    ∫^*_{P'} g dμ for μ measurable D, P ⊆ P' and g ≥ 0, Federer 2.4.10.
    Supporting lemma. *)
Lemma allard_subset_upper_restrict (D P P' : set X) (g : X -> \bar R) :
  measure_measurable mu D -> P `<=` P' -> (forall x, 0 <= g x) ->
  measure_subset_upper_integral (measure_restrict mu D) P
    (partial_function_total (g : X -> extended_real_line R)) <= UI P' g.
Proof.
move=> measurable_D PP' g0.
rewrite /measure_subset_upper_integral restricted_upper_integral_zero_extension //.
rewrite -/(measure_subset_upper_integral mu P' _) allard_subset_upper_cut.
have -> : measure_upper_integral mu (partial_function_zero_extension (0 : extended_real_line R) D
    (partial_function_zero_extension (0 : extended_real_line R) P
      (partial_function_total (g : X -> extended_real_line R)))) =
    measure_upper_integral mu (partial_function_total
      (allard_cut D (allard_cut P g) : X -> extended_real_line R)).
  apply: measure_upper_integral_graph_equivalent=> x y.
  rewrite partial_function_zero_extension_graph allard_zero_extension_totalE /= /allard_cut.
  case: (asboolP (D x))=> hD; split.
  - by move=> [[_ ->]|[]].
  - by move=> <-; left.
  - by move=> [[]|[_ ->]].
  - by move=> <-; right.
apply: allard_upper_total_mono=> x.
rewrite /allard_cut; case: (asboolP (D x))=> _; last first.
  by case: (asboolP (P' x))=> // _; exact: g0.
case: (asboolP (P x))=> hx; last by case: (asboolP (P' x))=> // _; exact: g0.
by rewrite asboolT //; exact: PP'.
Qed.

End SubsetUpperIntegral.

(** Source for [allard_term_le_sum]: a term of a finite sum of
    nonnegative extended real numbers does not exceed the sum. Supporting
    lemma. *)
Lemma allard_term_le_sum (R : realType) (I : eqType) (s : seq I) (F : I -> \bar R) q :
  (forall i, i \in s -> 0 <= F i) -> q \in s -> F q <= \sum_(i <- s) F i.
Proof.
elim: s=> // i s IH F0; rewrite inE big_cons=> /orP [/eqP ->|qs].
  rewrite -[X in X <= _]adde0; apply: leeD2l.
  by rewrite big_seq; apply: sume_ge0=> j js; apply: F0; rewrite inE js orbT.
rewrite -[X in X <= _]add0e; apply: leeD; first by apply: F0; exact: mem_head.
by apply: IH=> // j js; apply: F0; rewrite inE js orbT.
Qed.

(** Source for [allard_subset_upper_agree]: if μ and ν agree on the subsets
    of a set P measurable for both, then ∫^*_P g dμ = ∫^*_P g dν, Federer
    2.4.10. Supporting lemma. *)
Lemma allard_subset_upper_agree (R : realType) (X : choiceType) (mu nu : set X -> \bar R)
    (P : set X) (g : partial_function X (extended_real_line R)) :
  is_measure mu -> is_measure nu -> measure_measurable mu P -> measure_measurable nu P ->
  (forall A, A `<=` P -> mu A = nu A) ->
  measure_subset_upper_integral mu P g = measure_subset_upper_integral nu P g.
Proof.
move=> hmu hnu mP nP same.
rewrite /measure_subset_upper_integral -!restricted_upper_integral_zero_extension //.
have -> // : measure_restrict mu P = measure_restrict nu P.
by apply: funext=> A; rewrite /measure_restrict same // => x [].
Qed.

Section LebesgueSelection.
Variable R : realType.
Local Notation S := (real_line_metric R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (lebesgue_scalar_is_measure R).
Local Notation UI A g :=
  (measure_subset_upper_integral L A (partial_function_total (g : S -> extended_real_line R))).

(** Source for [allard_lebesgue_regular]: L^1 is a regular measure,
    Federer 2.5.17 and 2.1.5. Supporting lemma. *)
Lemma allard_lebesgue_regular : is_regular_measure L.
Proof.
move=> A; have [B [AB [borel_B LB]]] := borel_regular_cover (lebesgue_scalar_borel_regular R) A.
exists B; split=> //; split=> //.
exact: (@borel_regular_borel_measurable R S L hL (lebesgue_scalar_borel_regular R) B borel_B).
Qed.

(** Source for [allard_lebesgue_interval_constant]: the upper integral of
    a constant c ≥ 0 over {τ : a < τ < b} equals c (b − a). Supporting
    lemma. *)
Lemma allard_lebesgue_interval_constant (a b c : R) :
  (a <= b)%R -> (0 <= c)%R -> UI `]a, b[ (fun _ => c%:E) = (c * (b - a))%:E.
Proof.
move=> ab c0; rewrite (allard_subset_upper_constant hL _ allard_lebesgue_regular c0).
by rewrite lebesgue_scalar_open_interval.
Qed.

Local Lemma reflection_pushforward :
  measure_pushforward (fun t : S => (- t)%R) L = L.
Proof.
have -> : (fun t : S => (- t)%R) = (fun t : S => 0 - t)%R.
  by apply: funext=> t; rewrite sub0r.
exact: scalar_reflection_shift_pushforward.
Qed.

(** Source for [allard_lebesgue_reflection_null]: L^1 is invariant under
    the reflection τ ↦ −τ, Federer 2.5.17. Supporting lemma. *)
Lemma allard_lebesgue_reflection_measure (N : set S) :
  L ((fun t : S => (- t)%R) @^-1` N) = L N.
Proof. by rewrite -[in RHS]reflection_pushforward. Qed.

(** Source for [allard_lebesgue_reflection]: ∫^* over {τ : a < τ < b} of
    g(−τ) equals ∫^* over {τ : −b < τ < −a} of g(τ), Federer 2.4.18 and
    2.5.17. Supporting lemma. *)
Lemma allard_lebesgue_reflection (a b : R) (g : S -> \bar R) :
  UI `]a, b[ (fun t => g (- t)%R) = UI `](- b)%R, (- a)%R[ g.
Proof.
rewrite !allard_subset_upper_cut.
rewrite -(measure_upper_integral_involution (@opprK R) reflection_pushforward).
apply: measure_upper_integral_graph_equivalent=> t y /=.
have iff : `]a, b[ (- t)%R = `](- b)%R, (- a)%R[ t.
  by rewrite /= !in_itv /= ltrNr ltrNl andbC.
by rewrite /allard_cut iff opprK.
Qed.

(** Source for [allard_lebesgue_threshold]: if g ≥ 0 on {τ : a < τ < b} and
    g ≥ c outside an L^1 null set, then ∫^* g ≥ c (b − a), Federer 2.4.2.
    Supporting lemma. *)
Lemma allard_lebesgue_threshold (a b c : R) (N : set S) (g : S -> \bar R) :
  (a <= b)%R -> L N = 0 -> (0 <= c)%R ->
  (forall t, `]a, b[ t -> 0 <= g t) -> (forall t, `]a, b[ t -> ~ N t -> c%:E <= g t) ->
  (c * (b - a))%:E <= UI `]a, b[ g.
Proof.
move=> ab LN c0 g0 gc.
pose A := `]a, b[ `\` N.
have measurable_A : measure_measurable L A.
  apply: (measure_measurable_difference hL); first exact: lebesgue_scalar_open_interval_measurable.
  exact: measure_null_measurable hL _ LN.
have cut0 : measure_almost_everywhere L (partial_extended_nonnegative_locus
    (partial_function_total (allard_cut `]a, b[ g : S -> extended_real_line R))).
  rewrite /measure_almost_everywhere -(measure_empty hL); congr L.
  apply/seteqP; split=> t // ht; apply: ht; exists (allard_cut `]a, b[ g t); split=> //.
  by rewrite /allard_cut; case: (asboolP _)=> // hab; exact: g0.
have lower := nonnegative_threshold_lower_integral_bound hL measurable_A c0 _ cut0.
have LA : (b - a)%:E <= L A.
  rewrite -lebesgue_scalar_open_interval //.
  have := measure_binary_cover hL (T := `]a, b[) (A := A) (B := N).
  rewrite LN adde0; apply=> t ht; have [tN|tN] := pselect (N t); [by right | by left].
rewrite EFinM; apply: le_trans (lee_wpmul2l _ LA) _; first by rewrite lee_fin.
rewrite allard_subset_upper_cut.
apply: le_trans (measure_lower_integral_le_upper hL _); apply: lower.
move=> t [hab tN]; exists (allard_cut `]a, b[ g t); split=> //.
by rewrite /allard_cut; case: (asboolP _)=> // _; exact: gc.
Qed.

(** Source for [allard_lebesgue_zero_almost]: if g ≥ 0 on
    {τ : a < τ < b} and ∫^* g ≤ 0 there, then g = 0 at L^1 almost all such
    τ, Federer 2.4.2. Supporting lemma. *)
Lemma allard_lebesgue_zero_almost (a b : R) (g : S -> \bar R) :
  (forall t, `]a, b[ t -> 0 <= g t) -> UI `]a, b[ g <= 0 ->
  L (`]a, b[ `&` [set t | g t != 0]) = 0.
Proof.
move=> g0 small.
have cut0 t : 0 <= allard_cut `]a, b[ g t.
  by rewrite /allard_cut; case: (asboolP _)=> // hab; exact: g0.
have zero : measure_upper_integral L
    (partial_function_total (allard_cut `]a, b[ g : S -> extended_real_line R)) = 0.
  apply/eqP; rewrite eq_le -allard_subset_upper_cut small /=.
  by apply: (allard_subset_upper_nonnegative hL)=> t hab; exact: g0.
have ae := nonnegative_zero_upper_integral_almost_zero hL cut0 zero.
have sub : `]a, b[ `&` [set t | g t != 0] `<=` ~` [set x | allard_cut `]a, b[ g x = 0].
  move=> t [hab gt]; rewrite /= /allard_cut; case: (asboolP (`]a, b[ t))=> [_ gt0|//].
  by move: gt; rewrite /= gt0 eqxx.
apply/eqP; rewrite eq_le (measure_nonnegative hL) andbT.
by rewrite -[X in _ <= X]ae; exact: measure_mono hL _ _ sub.
Qed.

(** Source for [allard_averaged_selection]: the averaged-function argument
    of the blueprint proof of Allard 6.1, p. 457: with
    Γ(τ) = Σ_q D_q^{-1} g_q(τ), if ∫^* Γ < K (b − a) over {τ : a < τ < b},
    then some t with a < t < b outside the null set N satisfies
    g_q(t) ≤ K D_q for every q. Supporting lemma. *)
Lemma allard_averaged_selection (I : eqType) (s : seq I) (g : I -> S -> \bar R) (D : I -> R)
    (a b K : R) (N : set S) :
  (a <= b)%R -> L N = 0 -> (0 <= K)%R ->
  (forall q t, q \in s -> `]a, b[ t -> 0 <= g q t) -> (forall q, q \in s -> 0 < D q)%R ->
  (forall q, q \in s -> UI `]a, b[ (g q) < +oo) ->
  \sum_(q <- s) (D q)^-1%:E * UI `]a, b[ (g q) < (K * (b - a))%:E ->
  exists t : S, [/\ `]a, b[ t, ~ N t & forall q, q \in s -> g q t <= (K * D q)%:E].
Proof.
move=> ab LN K0 g0 D0 gfin small.
pose Gamma (t : S) := \sum_(q <- s) (D q)^-1%:E * g q t.
have terms0 q t : q \in s -> `]a, b[ t -> 0 <= (D q)^-1%:E * g q t.
  move=> qs hab; apply: mule_ge0; last exact: g0.
  by rewrite lee_fin invr_ge0 ltW // D0.
have scaled_fin q : q \in s -> UI `]a, b[ (fun t => (D q)^-1%:E * g q t) < +oo.
  move=> qs; rewrite (allard_subset_upper_scale hL) ?invr_gt0 ?D0 //.
  by rewrite lte_mul_pinfty // ?lee_fin ?invr_ge0 ?ltW ?D0 // gfin.
have sum_bound := @allard_subset_upper_sum R S L hL I `]a, b[ s
  (fun q t => (D q)^-1%:E * g q t) allard_lebesgue_regular terms0 scaled_fin.
have Gamma_bound : UI `]a, b[ Gamma < (K * (b - a))%:E.
  apply: le_lt_trans small; apply: le_trans sum_bound _.
  rewrite big_seq [in X in _ <= X]big_seq; apply: lee_sum=> q qs.
  by rewrite (allard_subset_upper_scale hL) ?invr_gt0 ?D0.
apply: contrapT=> none.
have Gamma_large t : `]a, b[ t -> ~ N t -> K%:E <= Gamma t.
  move=> hab tN; apply: contrapT=> /negP; rewrite -ltNge=> Gt; apply: none.
  exists t; split=> // q qs.
  rewrite mulrC EFinM -lee_pdivrMl ?D0 //; apply: le_trans (ltW Gt).
  rewrite /Gamma; apply: (@allard_term_le_sum R I s (fun i => (D i)^-1%:E * g i t) q)=> // i i_s.
  exact: terms0.
have Gamma0 t : `]a, b[ t -> 0 <= Gamma t.
  by move=> hab; rewrite /Gamma big_seq; apply: sume_ge0=> q qs; exact: terms0.
have := le_lt_trans (allard_lebesgue_threshold ab LN K0 Gamma0 Gamma_large) Gamma_bound.
by rewrite ltxx.
Qed.

End LebesgueSelection.
