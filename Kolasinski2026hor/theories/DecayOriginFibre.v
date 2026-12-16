(** Kolasiński, proof of Lemma 9.10. The height bound on the support
    leaves only the origin in the supported fibre over zero. All
    other points in the fibre have zero density. The multiplicity
    condition therefore gives the repeated zero value. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  MeasureUP MeasureBasic MeasureAlmostBasic MeasureSupport MeasureSupportUP CoveringFamilyUP MetricClosedBalls
  MetricDensities MetricDensityZero MetricDensityNumericalBounds PartialFunctionUP InnerNormedTopology
  NonnegativeSum NonnegativeSumSupport NonnegativeSumRestriction.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement.
From Menne2012 Require Import Lemma57Statement ProjectionPairGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayOriginFibre.
Variables (R : realType) (k l Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation n := (k+l)%N.
Local Notation MP := (menne_multiple_point_space (X l) Q).
Variables (mu : set (X n) -> \bar R) (A : set (X n)) (r c : R).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variable f : X k -> MP.
Local Notation fibre := (menne2012_fibre p A (0 : X k)).
Local Notation X1 := (menne2012_X1 mu p A r Q).
Local Notation upper := (upper_metric_density k mu).

Theorem mk2_9_10_origin_fibre :
  is_measure mu -> menne_3_14_projections T p q -> 0 < r -> c < 1 -> A (0 : X n) ->
  partial_function_graph (metric_density k mu) (0 : X n) (Q%:R)%:E ->
  (forall z, A z -> measure_support mu z -> N l (q z) <= c*N n z) ->
  menne2012_f_requirement mu p q A r f ->
  X1 (0 : X k) /\ f 0 = menne_repeated_point Q (0 : X l).
Proof.
move=> hm projections r0 c1 A0 density0 height requirement.
have p0 : p (0:E n) = 0 by rewrite -hom_as_linearE linear0.
have q0 : q (0:E n) = 0 by rewrite -hom_as_linearE linear0.
have fibre0 : fibre (0:X n) := conj A0 p0.
have supported_only z : fibre z -> measure_support mu z -> z = 0.
  move=> [Az pz] support_z.
  have [_ _ square_norm] := menne_projection_norms projections z.
  rewrite pz inner_norm0 expr0n add0r in square_norm.
  have norm_equal := congr1 Num.sqrt square_norm.
  rewrite !sqrtr_sqr !ger0_norm ?inner_norm_nonnegative // in norm_equal.
  apply/eqP; rewrite -(@inner_norm_eq0 R (E n) _ (IP n) z).
  rewrite eq_le (inner_norm_nonnegative (IP n) z) andbT leNgt; apply/negP=> positive.
  have strict : c*N n z < N n z by rewrite -[ltRHS]mul1r ltr_pM2r.
  have compare : N n z <= c*N n z by rewrite {1}norm_equal; exact: height z Az support_z.
  by move: (lt_le_trans strict compare); rewrite ltxx.
have outside_zero z : ~ measure_support mu z -> upper z = 0%E.
  rewrite measure_support_formula=> absent.
  have [W [W_open W_null] Wz] : (\bigcup_(W in [set W | open W /\ mu W = 0%E]) W) z.
    by apply: contrapT=> missed; exact: absent missed.
  have near_W : nbhs z W by move: W_open; rewrite openE=> near; exact: near z Wz.
  have [s s0 subset] := (metricType_numDomainType.nbhs_mdistP z W).1 near_W.
  apply: (@metric_upper_density_zero_iff_small R (X n) k mu z hm).2=> epsilon epsilon0.
  exists s; split=> // t /andP[t0 ts].
  have sub : metric_closed_ball z t `<=` W.
    by move=> y in_ball; apply: subset; exact: le_lt_trans in_ball ts.
  have mass := measure_null_subset hm sub W_null.
  by rewrite /metric_ball_density mass mul0e lee_fin (ltW epsilon0).
have upper_other z : fibre z -> z <> 0 -> upper z = 0%E.
  by move=> fz distinct; apply: outside_zero=> support_z; exact: distinct (supported_only z fz support_z).
have upper0 : upper 0 = (Q%:R)%:E := density0.1.
have sum_fibre : nonnegative_sum fibre upper = (Q%:R)%:E.
  have zero_subset : [set (0:X n)] `<=` fibre by move=> z ->.
  rewrite (@nonnegative_sum_split R (X n) fibre [set (0:X n)] upper
    (fun z _ => (@metric_densities_nonnegative R (X n) k mu z hm).2)).
  rewrite (setIidr zero_subset).
  have remaining : nonnegative_sum (fibre `\` [set (0:X n)]) upper = 0%E.
    by apply: nonnegative_sum_zero=> z [fz distinct]; exact: upper_other.
  by rewrite remaining adde0 nonnegative_sum_singleton upper0 ?lee_fin ?ler0n.
have in_X1 : X1 0.
  split; first by rewrite /metric_closed_ball /mkset mdistxx ltW.
  split; first exact: sum_fibre.
  move=> z fz; case: (eqVneq z 0)=> [->|distinct]; first by exists Q.
  exists 0%N; change (partial_function_graph (metric_density k mu) z 0%E).
  apply: (@metric_density_zero_iff_upper_zero R (X n) k mu z hm).2.
  apply: (@upper_other z fz).
  by move=> equal; move: distinct; rewrite equal eqxx.
split; first exact: in_X1.
have density_f := requirement (0:X k) (0:X n) in_X1 fibre0.
have multiplicity := partial_function_single_valued density_f density0.
rewrite q0 in multiplicity.
have count_f : menne_multiplicity (f 0) (0 : X l) = Q.
  by move: (EFin_inj multiplicity)=> /eqP; rewrite eqr_nat=> /eqP.
have [v tuple_f] := menne_qpoint_tuple_exists (f 0).
have v_count : menne_atom_count v 0 = Q.
  by change (menne_multiplicity (menne_qpoint_of_tuple v) 0 = Q); rewrite tuple_f.
have all_v : all (pred1 (0 : X l)) v by rewrite all_count size_tuple -/(menne_atom_count v 0) v_count.
have repeats : v = [tuple (0:X l) | i < Q].
  apply: eq_from_tnth=> i; rewrite tnth_mktuple; apply/eqP.
  by have zero_at := (elimT allP all_v) _ (mem_tnth i v); move: zero_at; rewrite /= eq_sym.
by rewrite -tuple_f repeats.
Qed.

End DecayOriginFibre.
