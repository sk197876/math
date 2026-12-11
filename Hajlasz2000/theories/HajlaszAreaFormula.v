(** Hajłasz (2000), proof of Theorem 12, pp. 237–238, area part:
    the area formula of Federer (1969), 3.2.3 and 3.2.5, pp. 243–244,
    for a Lipschitzian extension of f|F, Federer 2.10.43, p. 201, and
    the passage to the limit over F_0 ⊆ F_1 ⊆ … by monotone
    convergence, Federer 2.4.7, p. 84, and 2.1.1(13), p. 53
    (blueprint, section 6); the signed case by Federer 2.4.4(3)(4)(6),
    p. 82. The Jacobian identity Jf_k = Jf a.e. on
    F_k (blueprint, Lemma 6.2) is a premise of
    [hajlasz_area_piece_jacobian]; it is proved in
    HajlaszJacobianAgreement.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness EuclideanLebesgueDimensions
  LipschitzUP PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  PartialExtendedOrderLoci PartialDensityProduct MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasurableFunctionUP MeasurableGraphEquivalence
  RestrictedFunctionMeasurability MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  SummableRealFunctionUP MeasureChangeOfDensity HausdorffMeasure
  ExtendedRealBoundsUP ExtendedRealBounds ExtendedRealOrderLimit
  TotalIncreasingIntegralSupremum NonnegativeSum NonnegativeSumSupport
  NonnegativeSumRestriction NonnegativeSumContinuity FibreNonnegativeSum
  EuclideanJacobianMeasurable JacobianDensityMeasure AreaNonnegativeWeighted
  ExtendedRealOrderTopology ExtendedRealPartial PartialFunctionPostcomposition
  PartialExtendedArithmetic MeasureUpperIntegralPositivePart
  MeasureIntegralNegation MeasureIntegralNegationLaw MeasureIntegralAddition
  MeasureIntegralPartsDifference MeasureIntegralUniqueness
  MeasurableExtendedParts FibreNumericalIntegrand.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [hajlasz_increasing_sets]: F_i ⊆ F_j for i <= j when
    F_i ⊆ F_{i+1}, as in Hajłasz (2000), Theorem 12, p. 237. *)
Lemma hajlasz_increasing_sets (Z : Type) (F : nat -> set Z) :
  (forall i, F i `<=` F i.+1) -> forall i j, (i <= j)%N -> F i `<=` F j.
Proof.
move=> hF i j; elim: j=> [|j ih]; first by rewrite leqn0=> /eqP ->.
rewrite leq_eqVlt ltnS=> /orP [/eqP ->|hij] //.
exact: subset_trans (ih hij) (hF j).
Qed.

(** Source for [hajlasz_eventually_constant_limit]: an eventually
    constant sequence of extended reals converges to its eventual
    value, Federer 2.1.1, p. 51. *)
Lemma hajlasz_eventually_constant_limit (R : realType) (v : nat -> \bar R)
    (z : \bar R) (N : nat) :
  (forall k, (N <= k)%N -> v k = z) -> extended_order_limit v z.
Proof.
move=> hv; split.
  by move=> c hc; exists N=> k hk; rewrite hv.
by move=> c hc; exists N=> k hk; rewrite hv.
Qed.

Section AreaFormula.
Variables (R : realType) (n m : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hY := (@euclidean_inner_productP R m).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation TY := (inner_metric_space hY).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation H := (@hausdorff_measure R TY n).
Local Notation hH := (@hausdorff_measure_is_measure R TY n).
Variable f : X -> Y.

(** Source for [hajlasz_area_piece]: the area formula of Federer
    3.2.3 and 3.2.5, pp. 243–244, in the form of
    [area_nonnegative_weighted_integral], for a Lipschitzian map phi
    of R^n agreeing with f on a measurable set F and for g 1_F with
    g >= 0 measurable; Hajłasz (2000), proof of Theorem 12,
    pp. 237–238. *)
Lemma hajlasz_area_piece (F : set T) (phi : T -> TY) (g : X -> R) :
  measure_measurable Leb F -> is_metric_lipschitz setT phi ->
  (forall x, F x -> phi x = f x) -> (forall x, 0 <= g x) ->
  is_measure_measurable_function Leb (real_total_integrand g) ->
  exists a : \bar R,
    is_measure_integral Leb (partial_density_product
      (partial_function_total (fun x => if x \in F then (g x)%:E else 0%E))
      (extended_euclidean_jacobian phi)) a /\
    is_measure_integral H (partial_function_total (fun y =>
      nonnegative_sum ([set x | f x = y] `&` F) (fun x => (g x)%:E))) a.
Proof.
move=> hF hphi hfphi hg0 hg.
pose u : X -> extended_real_line R :=
  fun x => if x \in F then (g x)%:E else 0%E.
have hu : is_measure_measurable_function Leb (partial_function_total u).
  have h := restricted_measurable_zero_extension hLeb
    (0 : extended_real_line R) hF
    (measurable_function_for_restricted_measure hLeb F hg).
  apply: (measurable_function_graph_equivalent _ h)=> x y.
  rewrite partial_function_zero_extension_graph real_total_integrand_graph.
  change ((F x /\ (g x)%:E = y \/ ~ F x /\ y = 0%E) <-> u x = y).
  rewrite /u; case: (pselect (F x))=> hx.
    by rewrite mem_set //; split; [case=> [[_ ->]|[]]|move=> <-; left].
  rewrite memNset //; split; first by case=> [[]|[_ ->]].
  by move=> <-; right.
have hu0 x : (0 <= u x)%E by rewrite /u; case: (x \in F); rewrite ?lee_fin.
have [a [ha hb]] := area_nonnegative_weighted_integral hphi hu hu0.
exists a; split.
  exact: ((measure_density_integral_iff hLeb
    (euclidean_jacobian_measure_laws phi)
    (extended_euclidean_jacobian_measurable hphi)
    (euclidean_jacobian_nonnegative_almost hphi) hu a).1 ha).
have e : (fun y => fibre_nonnegative_sum phi u y) =
    (fun y => nonnegative_sum ([set x | f x = y] `&` F) (fun x => (g x)%:E)).
  apply: funext=> y; rewrite /fibre_nonnegative_sum /u nonnegative_sum_restrict.
  congr nonnegative_sum; apply/seteqP; split=> x [hxy hx]; split=> //=.
    by rewrite -(hfphi x hx).
  by rewrite (hfphi x hx).
by rewrite -e.
Qed.

(** Source for [hajlasz_area_piece_jacobian]: the area formula for
    g 1_F with the Jacobian J of the blueprint, Theorem 6.3, given
    that the Jacobian of the Lipschitzian map phi equals J almost
    everywhere on F (blueprint, Lemma 6.2); Hajłasz (2000), proof of
    Theorem 12, pp. 237–238. *)
Lemma hajlasz_area_piece_jacobian (F : set T) (phi : T -> TY) (g J : X -> R) :
  measure_measurable Leb F -> is_metric_lipschitz setT phi ->
  (forall x, F x -> phi x = f x) -> (forall x, 0 <= g x) ->
  is_measure_measurable_function Leb (real_total_integrand g) ->
  measure_almost_everywhere Leb [set x : T | F x ->
    partial_function_graph (extended_euclidean_jacobian phi) x (J x)%:E] ->
  exists a : \bar R,
    is_measure_integral Leb (partial_function_total (fun x =>
      if x \in F then (g x*J x)%:E else 0%E)) a /\
    is_measure_integral H (partial_function_total (fun y =>
      nonnegative_sum ([set x | f x = y] `&` F) (fun x => (g x)%:E))) a.
Proof.
move=> hF hphi hfphi hg0 hg hJ.
have [a [ha hb]] := hajlasz_area_piece hF hphi hfphi hg0 hg.
exists a; split=> //.
apply: (measure_integral_almost_equal hLeb ha).
have hdef := euclidean_jacobian_nonnegative_almost hphi.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hdef hJ)).
move=> x [[j [hj _]] hJx].
case: (pselect (F x))=> hx.
  exists (g x*J x)%:E; split; last by rewrite /= mem_set.
  apply/partial_density_product_graph.
  exists (g x)%:E, (J x)%:E; split; first by rewrite /= mem_set.
  by split; [exact: hJx|rewrite EFinM].
exists 0%E; split; last by rewrite /= memNset.
apply/partial_density_product_graph.
exists 0%E, j; split; first by rewrite /= memNset.
by split=> //; rewrite mul0e.
Qed.

(** Source for [hajlasz_area_assembly]: the passage to the limit in
    Hajłasz (2000), proof of Theorem 12, p. 238, by the monotone
    convergence theorem, Federer 2.4.7, p. 84, applied on both sides,
    with Federer 2.1.1(13), p. 53, for the fibre sums; blueprint,
    proof of Theorem 6.3. *)
Lemma hajlasz_area_assembly (F : nat -> set T) (g J : X -> R)
    (a : nat -> \bar R) :
  (forall i, F i `<=` F i.+1) -> Leb (~` \bigcup_i F i) = 0%E ->
  (forall x, 0 <= g x) -> (forall x, 0 <= J x) ->
  (forall k, is_measure_integral Leb (partial_function_total (fun x =>
      if x \in F k then (g x*J x)%:E else 0%E)) (a k)) ->
  (forall k, is_measure_integral H (partial_function_total (fun y =>
      nonnegative_sum ([set x | f x = y] `&` F k) (fun x => (g x)%:E)))
    (a k)) ->
  exists b : \bar R,
    is_measure_integral Leb (real_total_integrand (fun x => g x*J x)) b /\
    is_measure_integral H (partial_function_total (fibre_nonnegative_sum f
      (fun x => if x \in ~` \bigcup_i F i then 0%E else (g x)%:E))) b.
Proof.
move=> hF hnull hg0 hJ0 ha hb.
have hFle := hajlasz_increasing_sets hF.
pose b := extended_real_sup [set c | exists k, c = a k].
have hsup : is_extended_real_supremum [set c | exists k, c = a k] b.
  by split; [exact: extended_real_sup_upper|exact: extended_real_sup_least].
exists b; split.
  pose v k x := if x \in F k then (g x*J x)%:E else 0%E.
  pose l x := if x \in \bigcup_i F i then (g x*J x)%:E else 0%E.
  have hgJ x : (0 <= (g x*J x)%:E)%E by rewrite lee_fin mulr_ge0.
  have hv0 k x : (0 <= v k x)%E by rewrite /v; case: (x \in F k).
  have hinc x : extended_increases_to (fun k => v k x) (l x).
    split.
      move=> i j hij; rewrite /v.
      case: (boolP (x \in F i))=> hi; last by case: (x \in F j).
      by rewrite mem_set //; exact: hFle hij x (set_mem hi).
    case: (pselect ((\bigcup_i F i) x))=> [[i _ hi]|hx].
      apply: (hajlasz_eventually_constant_limit (N := i))=> k hik.
      have hk : F k x := hFle i k hik x hi.
      have hU : (\bigcup_i F i) x by exists i.
      by rewrite /v /l !mem_set.
    apply: (hajlasz_eventually_constant_limit (N := 0%N))=> k _.
    have hk : ~ F k x by move=> hk; apply: hx; exists k.
    by rewrite /v /l !memNset.
  have hl := total_increasing_integral_supremum hLeb hv0 hinc ha hsup.
  apply: (measure_integral_almost_equal hLeb hl).
  apply: (measure_almost_everywhere_mono hLeb _ hnull).
  move=> x hx; exists (g x*J x)%:E; split; last first.
    exact/real_total_integrand_graph.
  by rewrite /= /l mem_set.
pose w k y := nonnegative_sum ([set x | f x = y] `&` F k) (fun x => (g x)%:E).
pose l y := nonnegative_sum ([set x | f x = y] `&` \bigcup_i F i)
  (fun x => (g x)%:E).
have hw0 k y : (0 <= w k y)%E := nonnegative_sum_nonnegative _ _.
have hinc y : extended_increases_to (fun k => w k y) (l y).
  apply: nonnegative_sum_increasing_limit.
  - by move=> i j hij x [hx hi]; split=> //; exact: hFle hij x hi.
  - by move=> k x [hx hk]; split=> //; exists k.
  by move=> x [hx [k _ hk]]; exists k.
have hl := total_increasing_integral_supremum hH hw0 hinc hb hsup.
have e : l = fibre_nonnegative_sum f
    (fun x => if x \in ~` \bigcup_i F i then 0%E else (g x)%:E).
  apply: funext=> y.
  rewrite /l /fibre_nonnegative_sum -nonnegative_sum_restrict.
  apply: nonnegative_sum_ext=> x _.
  by rewrite in_setC; case: (x \in \bigcup_i F i).
by rewrite -e.
Qed.

(** Source for [hajlasz_positive_part_measurable]: the positive part
    g^+ = sup {g, 0} of an L^n measurable function is L^n measurable,
    Federer 2.3.2, p. 74. *)
Lemma hajlasz_positive_part_measurable (g : X -> R) :
  is_measure_measurable_function Leb (real_total_integrand g) ->
  is_measure_measurable_function Leb
    (real_total_integrand (fun x => Num.max (g x) 0)).
Proof.
move=> hg; have h := measurable_extended_positive_part hLeb hg.
apply: (measurable_function_graph_equivalent _ h)=> x z.
rewrite real_total_integrand_graph; split.
  by move=> [y [hy <-]]; move/real_total_integrand_graph: hy=> <-;
    rewrite /extended_positive_part EFin_max.
move=> <-; exists (g x)%:E; split; first exact/real_total_integrand_graph.
by rewrite /extended_positive_part EFin_max.
Qed.

(** Source for [hajlasz_negative_part_measurable]: the negative part
    g^- = sup {-g, 0} of an L^n measurable function is L^n
    measurable, Federer 2.3.2, p. 74. *)
Lemma hajlasz_negative_part_measurable (g : X -> R) :
  is_measure_measurable_function Leb (real_total_integrand g) ->
  is_measure_measurable_function Leb
    (real_total_integrand (fun x => Num.max (- g x) 0)).
Proof.
move=> hg; have h := measurable_extended_negative_part hLeb hg.
apply: (measurable_function_graph_equivalent _ h)=> x z.
rewrite real_total_integrand_graph; split.
  by move=> [y [hy <-]]; move/real_total_integrand_graph: hy=> <-;
    rewrite /extended_negative_part /extended_positive_part EFin_max.
move=> <-; exists (g x)%:E; split; first exact/real_total_integrand_graph.
by rewrite /extended_negative_part /extended_positive_part EFin_max.
Qed.

(** Source for [hajlasz_max_mul_nonnegative]: sup {r j, 0} =
    sup {r, 0} j for j >= 0, used for the parts of g Jf in Federer
    2.4.4(6), p. 82. *)
Lemma hajlasz_max_mul_nonnegative (r j : R) :
  0 <= j -> Num.max (r*j) 0 = Num.max r 0*j.
Proof.
move=> hj; case: (leP 0 r)=> hr.
  by rewrite !max_l ?mulr_ge0.
rewrite mul0r; apply: max_r.
by rewrite mulr_le0_ge0 // ltW.
Qed.

(** Source for [hajlasz_area_signed]: Hajłasz (2000), Theorem 12,
    p. 237, for g Jf summable, from the formula for g^+ and g^-, as in
    Federer 3.2.3(2), p. 243, by 2.4.4(3)(4)(6), p. 82, and the
    signed fibre sum of 2.1.1(4), p. 52, and 2.5.10, p. 101;
    blueprint, proof of Theorem 6.4. *)
Lemma hajlasz_area_signed (A : set T) (g J : X -> R) (P N : \bar R) (c : R) :
  (forall x, 0 <= J x) ->
  is_measure_integral Leb (real_total_integrand (fun x => g x*J x)) c%:E ->
  is_measure_integral Leb
    (real_total_integrand (fun x => Num.max (g x) 0*J x)) P ->
  is_measure_integral Leb
    (real_total_integrand (fun x => Num.max (- g x) 0*J x)) N ->
  is_measure_integral H (partial_function_total (fibre_nonnegative_sum f
    (fun x => if x \in A then 0%E else (Num.max (g x) 0)%:E))) P ->
  is_measure_integral H (partial_function_total (fibre_nonnegative_sum f
    (fun x => if x \in A then 0%E else (Num.max (- g x) 0)%:E))) N ->
  is_measure_integral H (fibre_numerical_integrand f
    (fun x => if x \in A then 0%E else (g x)%:E)) c%:E.
Proof.
move=> hJ0 hc hP hN hPH hNH.
have [P' [N' [hP' [hN' hs]]]] := (measure_integral_parts_iff hLeb _ _).1 hc.
have ePP : P' = P.
  apply: (measure_integral_unique hP').
  apply: (measure_integral_graph_equivalent _ hP)=> x z.
  rewrite real_total_integrand_graph; split.
    move=> <-; exists (g x*J x)%:E; split.
      exact/real_total_integrand_graph.
    by rewrite /extended_positive_part -EFin_max hajlasz_max_mul_nonnegative.
  move=> [y [hy <-]]; move/real_total_integrand_graph: hy=> <-.
  by rewrite /extended_positive_part -EFin_max hajlasz_max_mul_nonnegative.
have eNN : N' = N.
  apply: (measure_integral_unique hN').
  apply: (measure_integral_graph_equivalent _ hN)=> x z.
  have e : (Num.max (- (g x*J x)) 0)%:E = (Num.max (- g x) 0*J x)%:E.
    by rewrite -mulNr hajlasz_max_mul_nonnegative.
  rewrite real_total_integrand_graph; split.
    move=> <-; exists (g x*J x)%:E; split.
      exact/real_total_integrand_graph.
    by rewrite /extended_negative_part /extended_positive_part -EFinN
      -EFin_max e.
  move=> [y [hy <-]]; move/real_total_integrand_graph: hy=> <-.
  by rewrite /extended_negative_part /extended_positive_part -EFinN -EFin_max e.
rewrite ePP eNN in hs.
have epos : (fun x => extended_positive_part
    (if x \in A then 0%E else (g x)%:E)) =
    (fun x => if x \in A then 0%E else (Num.max (g x) 0)%:E).
  apply: funext=> x; rewrite /extended_positive_part.
  by case: (x \in A); rewrite ?maxxx // EFin_max.
have eneg : (fun x => extended_negative_part
    (if x \in A then 0%E else (g x)%:E)) =
    (fun x => if x \in A then 0%E else (Num.max (- g x) 0)%:E).
  apply: funext=> x; rewrite /extended_negative_part /extended_positive_part.
  by case: (x \in A); rewrite ?oppe0 ?maxxx // -EFinN EFin_max.
have hpos : is_measure_integral H (partial_function_total (fun y =>
    fibre_nonnegative_sum f (fun x => extended_positive_part
      (if x \in A then 0%E else (g x)%:E)) y)) P.
  by rewrite epos.
have hneg : is_measure_integral H (partial_function_total (fun y =>
    fibre_nonnegative_sum f (fun x => extended_negative_part
      (if x \in A then 0%E else (g x)%:E)) y)) N.
  by rewrite eneg.
exact: (measure_integral_add hH hpos (measure_integral_negation hH hneg) hs).
Qed.
End AreaFormula.
