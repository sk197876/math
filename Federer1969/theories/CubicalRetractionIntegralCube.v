(** Federer (1969), 4.2.7, printed p. 405, second equation of the proof:
      int_A (u_m)^(-m) dL^n = 2^n n! int_B (u_m)^(-m) dL^n = 2^n (n m),
    where A = {x : |x_i| <= 1 for i = 1, ..., n}. By 4.2.6, p. 404, A is
    the union of the L^n almost disjointed family of the images of B under
    the 2^n n! signed permutations; these belong to Xi, so that u_m is
    invariant under them, and they preserve L^n (2.7.16, p. 135). The
    integrals over the members of the family are values of the measure
    psi with psi(S) = int_S (u_m)^(-m) dL^n for L^n measurable S
    (2.4.10, p. 85). *)
From mathcomp Require Import all_boot all_order all_algebra all_fingroup
  boolp classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric FiniteCoordinates ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  PartialZeroExtension PartialExtendedOrderLoci
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableZeroExtension MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureNonnegativeIntegral
  MeasureSubsetIntegral MeasurePushforward MeasureBijectionUP
  MeasureBijectionIntegralTransport MeasureDensityUP MeasureDensity
  MeasureDensityNullSets EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  TopologicalBorel CubicalRetraction CubicalRetractionSymmetry
  CubicalRetractionSignedPermutation CubicalRetractionChambers
  CubicalRetractionIntegralWeight CubicalRetractionIntegralSimplex
  CubicalRetractionIntegralChamber.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubeIntegral.
Variable R : realType.
Variable n : nat.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation A := (@cubical_unit_cube R n).
Local Notation B := (@cubical_chamber R n).
Local Notation f := (@cubical_weight_power R n).
Local Notation xi := (@cubical_signed_permutation R n).
Local Notation J := ({ffun 'I_n -> bool} * 'S_n)%type.
Local Notation ext := (partial_function_zero_extension
  (0 : extended_real_line R)).
Local Notation total := partial_function_total.
Local Notation psi m := (measure_with_density Leb (total (f m))).

(** Local: open sets are L^n measurable (2.2.3, p. 60, and 2.7.16,
    p. 135). *)
Let open_measurable (U : set E) : open U -> measure_measurable Leb U.
Proof.
by move=> hU; apply: euclidean_borel_measurable; exact: open_borel_set.
Qed.

(** Local: the identity map is continuous. *)
Let id_continuous (T : topologicalType) : continuous (@id T).
Proof. by move=> x; exact: cvg_id. Qed.

(** Source for [cubical_weight_power_total_measurable]: u_m^(-m) is
    L^n measurable, 2.3.2, p. 73; supporting Federer 4.2.7, p. 405. *)
Lemma cubical_weight_power_total_measurable m :
  is_measure_measurable_function Leb (total (f m)).
Proof.
exact: (cubical_weight_power_measurable hLeb m open_measurable
  (@id_continuous _)).
Qed.

(** Source for [cubical_weight_power_nonnegative]: u_m^(-m) >= 0;
    supporting Federer 4.2.7, p. 405. *)
Lemma cubical_weight_power_nonnegative m :
  measure_almost_everywhere Leb
    (partial_extended_nonnegative_locus (total (f m))).
Proof.
rewrite /measure_almost_everywhere.
have -> : ~` partial_extended_nonnegative_locus (total (f m)) = set0.
  apply/seteqP; split=> x // hx; apply: hx.
  by exists (f m x); split=> //; exact: cubical_weight_power_ge0.
exact: (measure_empty hLeb).
Qed.

(** Source for [cubical_zero_extension_nonnegative]: the zero extensions
    of u_m^(-m) are nonnegative; supporting Federer 4.2.7, p. 405. *)
Lemma cubical_zero_extension_nonnegative m (S : set E) :
  measure_almost_everywhere Leb
    (partial_extended_nonnegative_locus (ext S (total (f m)))).
Proof.
rewrite /measure_almost_everywhere.
have -> : ~` partial_extended_nonnegative_locus (ext S (total (f m))) =
    set0.
  apply/seteqP; split=> x // hx; apply: hx.
  case: (pselect (S x))=> hx.
    exists (f m x); split; last exact: cubical_weight_power_ge0.
    by apply/partial_function_zero_extension_graph; left.
  exists 0%E; split=> //.
  by apply/partial_function_zero_extension_graph; right.
exact: (measure_empty hLeb).
Qed.

(** Source for [cubical_weight_density_integral]: psi(S) =
    int_S u_m^(-m) dL^n for every L^n measurable set S, where psi is the
    measure of Federer 2.4.10, p. 85; supporting 4.2.7, p. 405. *)
Lemma cubical_weight_density_integral m (S : set E) :
  measure_measurable Leb S ->
  is_measure_subset_integral Leb S (total (f m)) (psi m S).
Proof.
move=> hS.
have hgm := measurable_zero_extension hLeb (0 : extended_real_line R) hS
  (cubical_weight_power_total_measurable m).
have [hI _] := nonnegative_measurable_function_integral hLeb hgm
  (cubical_zero_extension_nonnegative m S).
rewrite (measure_with_density_laws Leb (total (f m)) S).
rewrite /measure_subset_upper_integral.
rewrite (measure_upper_integral_unique
  (measure_upper_integral_specification _ _) hI.2.1).
exact: hI.
Qed.

(** Source for [cubical_signed_permutation_bijection]: a signed
    permutation is a measure bijection of L^n onto itself, 2.7.16,
    p. 135; supporting Federer 4.2.7, p. 405. *)
Lemma cubical_signed_permutation_bijection s pi :
  is_measure_bijection Leb Leb (xi s pi)
    (xi (cubical_signed_permutation_inverse s pi) pi^-1).
Proof.
constructor; [exact: cubical_signed_permutationK |
  exact: cubical_signed_permutationKV |].
apply: funext=> S; rewrite /measure_pushforward.
exact: cubical_signed_permutation_preimage.
Qed.

(** Source for [cubical_weight_density_chamber]: psi(xi[B]) = psi(B) for
    every signed permutation xi, because xi belongs to Xi and preserves
    L^n; Federer 4.2.6, p. 404, and 4.2.7, p. 405. *)
Lemma cubical_weight_density_chamber m s pi : (m <= n)%N ->
  psi m (xi s pi @` B) = psi m B.
Proof.
move=> hmn.
have hB := @cubical_chamber_measurable R n.
have h1 := cubical_weight_density_integral m
  (cubical_signed_permutation_measurable s pi hB).
have h2 := cubical_weight_density_integral m hB.
have h3 := (measure_bijection_integral_iff hLeb
  (cubical_signed_permutation_bijection s pi) _ _).2 h1.
apply: (measure_integral_unique _ h2).
apply: (measure_integral_graph_equivalent _ h3)=> x z.
have hx : (xi s pi @` B) (xi s pi x) = B x.
  apply: propext; split; last by move=> hb; exists x.
  by move=> [y hy /(can_inj (cubical_signed_permutationK s pi)) <-].
rewrite /= !partial_function_zero_extension_graph hx /=.
by rewrite (cubical_weight_power_symmetry x hmn
  (@federer_4_2_6_signed_permutation_symmetry R n s pi)).
Qed.

(** Source for [cubical_cube_weight_integral]: the second equation of
    the proof of Federer 4.2.7, p. 405:
    int_A (u_m)^(-m) dL^n = 2^n n! int_B (u_m)^(-m) dL^n = 2^n (n m). *)
Theorem cubical_cube_weight_integral m : (m <= n)%N ->
  is_measure_subset_integral Leb A (total (f m))
    ((2 ^ n * 'C(n, m))%:R%:E).
Proof.
move=> hmn.
have hpsi := measure_with_density_is_measure hLeb
  (cubical_weight_power_nonnegative m).
have hlaws := measure_with_density_laws Leb (total (f m)).
have hmeas (p : J) : measure_measurable (psi m) (xi p.1 p.2 @` B).
  apply: (measure_with_density_measurable hLeb
    (cubical_weight_power_nonnegative m)).
  exact: (cubical_signed_permutation_measurable _ _
    (@cubical_chamber_measurable R n)).
have hsum : psi m A = (\sum_(p <- enum {: J}) psi m B)%E.
  rewrite federer_4_2_6_cube_union.
  have -> : [set: J] = [set p | p \in enum {: J}].
    by apply/seteqP; split=> p //= _; rewrite mem_enum.
  rewrite (measure_null_overlap_union hpsi (enum_uniq _) hmeas).
    by apply: eq_bigr=> p _; exact: cubical_weight_density_chamber.
  move=> p q hpq; apply: (measure_density_null_set hLeb hlaws).
  exact: federer_4_2_6_cube_chambers_disjoint.
have hAv := cubical_weight_density_integral m
  (@cubical_unit_cube_measurable R n).
have eB := measure_integral_unique (cubical_weight_density_integral m
  (@cubical_chamber_measurable R n)) (cubical_chamber_weight_integral R hmn).
rewrite hsum eB sumEFin big_const_seq count_predT -cardE in hAv.
rewrite federer_4_2_6_cube_chamber_count iter_addr_0 in hAv.
have hf0 : (m`! * (n - m)`!)%:R != 0 :> R.
  by rewrite pnatr_eq0 muln_eq0 negb_or -!lt0n !fact_gt0.
have e : ((m`! * (n - m)`!)%:R^-1 : R) *+ (2 ^ n * n`!) =
    (2 ^ n * 'C(n, m))%:R.
  rewrite -(bin_fact hmn) mulnA -[_ *+ (_ * _)]mulr_natr.
  by rewrite [X in _ * X]natrM mulrCA mulVf // mulr1.
by rewrite e in hAv.
Qed.

End CubeIntegral.
