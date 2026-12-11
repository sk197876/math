(** Allard (1972), 6.4, pp. 458–459.
    The limit has positive lower density by 5.4. Choose
    a countable cover by relatively compact balls with
    null limiting boundary and bounded approximating mass
    and variation. The integral cuts assemble to give the
    integral weak closure used in the compactness theorem. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals ereal topology sequences normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness MetricDensities
  MetricClosedBalls CoveringFamilyUP MetricSubsetBackground EuclideanClosedBallCompact
  EuclideanLebesgueHaar CountableBaseLindelof CountableFamilySequence
  MeasureUP MeasureBasic RadonBorelRegularity RadonMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardLocalVarifolds AllardLocalFirstVariation AllardLocalWeightRegularity
  AllardCompactnessStatement AllardCompactnessAssembly
  AllardCompactnessPositiveDensity AllardCompactnessNullBoundaryBall
  AllardCompactnessIntegralCut AllardLocalIntegralAssembly AllardMonotonicityLemma.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Import numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessTheorem.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation B := (@metric_closed_ball R X).
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).

Theorem allard_6_4_integral_weak_closure (U : set X) (G : nat -> set X) (M : nat -> R) :
  (k.+1 <= n)%N ->
  open U -> (forall i, open (G i)) -> (forall i, G i `<=` U) ->
  U = \bigcup_i G i -> (forall i, 0 <= M i) ->
  forall (V_ : nat -> allard_weak_space R (L U)) (V : allard_weak_space R (L U)),
    (forall j, @allard_6_4_set R n k.+1 U G M (V_ j)) ->
    allard_local_varifold V -> V_ @ \oo --> V -> is_local_integral_varifold V.
Proof.
move=> dim open_U open_G G_U cover_G M0 V_ V in_set is_V weak.
pose mu v := @local_varifold_weight R n k.+1 U v.
pose eta v := @allard_local_total_first_variation R n k.+1 U v.
have integral_V_ j := (in_set j).1.
have is_V_ j := (integral_V_ j).1.
have [finite_V_ finite_V limit_bounds lower] :=
  @allard_6_4_positive_density R n k.+1 U G M V_ V
    open_U open_G G_U cover_G in_set is_V weak.
have measure_mu := allard_local_weight_is_measure is_V.
have regular_mu := allard_local_weight_borel_regular open_U is_V.
pose admissible (K : set X) := exists i, [ /\ compact K, K `<=` G i &
  mu V (K `\` interior K) = 0%E ].
pose family := [set O : set X | exists K, admissible K /\ O = interior K].
have open_family O : family O -> open O by move=> [K [_ ->]]; exact: open_interior.
have cover_family : U `<=` \bigcup_(O in family) O.
  move=> a Ua.
  have [i _ G_a] : (\bigcup_j G j) a by rewrite -cover_G.
  have [e e0 inside] := (metricType_numDomainType.nbhs_mdistP a (G i)).1
    (open_nbhs_nbhs (conj (open_G i) G_a)).
  pose r := e/2.
  have r0 : 0 < r by rewrite /r divr_gt0 ?ltr0n.
  have re : r < e.
    by rewrite /r ltr_pdivrMr ?ltr0n // -[e in ltLHS]mulr1 ltr_pM2l ?ltr1n.
  have B_G : B a r `<=` G i by move=> x close_x; exact: inside x (le_lt_trans close_x re).
  have B_U : B a r `<=` U := subset_trans B_G (G_U i).
  have compact_B := @euclidean_closed_metric_ball_compact R n a r.
  have finite_B := @allard_local_weight_compact_finite R n k.+1 U V
    (B a r) open_U is_V finite_V compact_B B_U.
  have [s [/andP [hs sr] null]] := @allard_6_4_null_boundary_ball R X (mu V) a r
    measure_mu regular_mu r0 finite_B.
  have half0 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
  have s0 : 0 < s := lt_trans half0 hs.
  exists (interior (B a s)).
  - exists (B a s); split=> //.
    exists i; split=> //.
    + exact: euclidean_closed_metric_ball_compact.
    + by move=> x ax; exact: B_G x (le_trans ax (ltW sr)).
  - change (nbhs a (B a s)).
    have open_s := @metric_open_ball_open R X a s.
    have a_s : metric_open_ball a s a by change (mdist a a < s); rewrite mdistxx.
    exact: (filterS (fun x hx => ltW hx) (open_nbhs_nbhs (conj open_s a_s))).
have [test basis] := euclidean_countable_open_base R n.
have [F [contained [countable_F cover_F]]] :=
  @countable_base_open_subcover X test U family basis open_family cover_family.
have [O [stream cover_O]] := @countable_family_as_sequence X [the choiceType of set X] F id countable_F.
have witness j : exists K, admissible K /\ interior K = O j.
  have [->|[A [FA ->]]] := stream j.
  - exists set0; split; last exact: interior0.
    exists 0%N; split.
    + exact: compact0.
    + exact: sub0set.
    + rewrite set0D; exact: measure_empty measure_mu.
  - have [K [usable equal]] := contained A FA.
    by exists K; split=> //; exact: esym equal.
have [K data] := choice witness.
have K_data j : compact (K j) /\ K j `<=` U.
  have [i [compact_K bounds _]] := (data j).1.
  exact: conj compact_K (subset_trans bounds (G_U i)).
have O_data j : open (O j) /\ O j `<=` K j.
  by rewrite -(data j).2; split; [exact: open_interior|exact: interior_subset].
apply: (@allard_6_4_local_integral_from_cuts R n k.+1 U V K O
  is_V K_data O_data _).
- by rewrite cover_O; exact: cover_F.
- move=> j.
  have [i [compact_K K_G null]] := (data j).1.
  have K_U := (K_data j).2.
  have mass_bound l : (mu (V_ l) (K j) <= (M i)%:E)%E.
    apply: le_trans (measure_mono (allard_local_weight_is_measure (is_V_ l)) K_G) _.
    apply: le_trans _ ((in_set l).2 i).
    rewrite -[leLHS]adde0.
    exact: leeD (lexx _) (measure_nonnegative
      (allard_local_total_first_variation_is_measure (is_V_ l)) _).
  have variation_bound l : (eta (V_ l) (interior (K j)) <= (M i)%:E)%E.
    have sub : interior (K j) `<=` G i := subset_trans (@interior_subset X _) K_G.
    apply: le_trans (measure_mono (allard_local_total_first_variation_is_measure (is_V_ l)) sub) _.
    apply: le_trans _ ((in_set l).2 i).
    rewrite -[leLHS]add0e.
    exact: leeD (measure_nonnegative (allard_local_weight_is_measure (is_V_ l)) _) (lexx _).
  exact: (@allard_6_4_compact_cut_integral R n k U (K j) (M i) V_ V
    dim open_U compact_K K_U (M0 i) integral_V_ is_V weak mass_bound variation_bound
    finite_V_ finite_V null lower).
Qed.

Theorem allard_6_4 : (k.+1 <= n)%N -> @allard_6_4_statement R n k.+1.
Proof.
move=> dim; apply: (@allard_6_4_of_integral_weak_closure R n k.+1).
move=> U G M open_U open_G G_U cover_G M0 V_ V members is_V weak.
exact: (@allard_6_4_integral_weak_closure U G M dim
  open_U open_G G_U cover_G M0 V_ V members is_V weak).
Qed.

End CompactnessTheorem.
