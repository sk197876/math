(** Whitney (1934), §12, (12.2) and (12.6), pp. 72–73.
    Near a point of the closed set the overlapping high-order
    tails tend uniformly to zero after differentiation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology sequences normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP Hom ContinuousMultilinearUP ContinuousMultilinearSealed
  PolynomialFunctions PolynomialRepresentations PolynomialTaylor PolynomialTaylorExactExpansion SymmetricForms SymmetricOperatorNorm
  NormDifferentialUP NormHigherDifferentialUP NormHigherDifferentialLocal NormClassHigherUP NormClassHigherFields
  InnerNearestUP FedererCoverRadius LipschitzRadiusOverlap EuclideanPartitionBallCoverUP
  EuclideanPartitionFamilyUP MetricClosedBalls WhitneyOverlapGeometry WhitneyDerivativeSums
  WhitneyExtensionFunction WhitneyFormBridge WhitneyModulusUP NormPartitionUnityUP
  NormLocallyFiniteFamilyUP SymmetricOperatorBoundary NormHigherDifferentialUnique
  EuclideanPartitionOverlapNeighborhood.
From Whitney1934 Require Import InfiniteExtensionFunction InfiniteExtensionOverlap
  InfiniteExtensionTailEstimate InfiniteExtensionSummand InfiniteExtensionDifference.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InfiniteExtensionLocalTail.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Variables (Y : lmodType R) (NY : Y -> R) (hNY : is_real_norm NY).
Local Notation Z i := (@ContinuousMultilinear.space R i E Y N NY hN hNY).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E Y N NY hN hNY).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E Y N NY hN hNY).
Local Notation hZ i := (ContinuousMultilinear.laws i hN hNY).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation ew i := (@ContinuousMultilinear.evaluation R i E R^o N abs hN hAbs).
Local Notation WN i := (@ContinuousMultilinear.norm R i E R^o N abs hN hAbs).
Local Notation hW i := (ContinuousMultilinear.laws i hN hAbs).
Local Notation coefficient := (polynomial_taylor_coefficient (K:=R)).
Local Notation opnorm := (symmetric_operator_norm hN.1 NY).
Variable A : set X.
Hypotheses (closed_A : closed A) (nonempty_A : A !=set0).
Variable xi : X -> X.
Hypothesis nearest : forall x, is_inner_nearest IP x A (xi x).
Local Notation Phi := ([set (~` A : set X)]).
Local Notation U := (\bigcup_(T in Phi) T).
Local Notation h := (federer_cover_radius Phi).
Local Notation dist x := (N (x-xi x)).
Variable S : set X.
Variables (sigma : X -> R) (v : X -> X -> R) (V : nat -> R).
Hypothesis cover : is_federer_partition_ball_cover Phi S.
Hypothesis partition : is_euclidean_partition_family (fun i => ew i) (fun i => WN i) Phi S sigma v.
Hypothesis V0 : forall j, 0 <= V j.
Hypothesis derivative_v : forall s x j w, S s -> U x ->
  has_norm_higher_differential N (fun l => ew l) (fun l => WN l) U (v s) j x w -> WN j w <= V j/h x^+j.
Variable P : nat -> X -> PolynomialFunction E Y.
Hypothesis degree : forall q a, A a -> (polynomial_degree (P q a) <= q)%N.
Hypothesis compatible : forall p q a j, A a -> (j <= p <= q)%N ->
  coefficient (P p a) j a = coefficient (P q a) j a.
Variable C : nat -> R.
Hypotheses (C0 : forall q, 0 <= C q)
  (compact_bound : forall q a j, A a -> N a <= (2:R)^+q -> (j<=q)%N ->
    (opnorm (coefficient (P q a) j a) <= (C q)%:E)%E).
Local Notation K := (whitney_12_partition_constant V).
Local Notation Ctail q := (whitney_12_coefficient_constant q (C q)).
Local Notation g order := (whitney_12_variable_order_extension P xi order partition).
Local Notation fixed p := (whitney_extension (P p) xi partition).

Theorem whitney_12_variable_order_local_tail :
  exists order : R -> nat, forall p i, (i <= p)%N -> forall a e, A a -> 0 < e -> exists delta,
    0 < delta /\ forall x (z : Z i), U x -> N (x-a) < delta ->
    has_norm_higher_differential N (fun j => ev j) (fun j => ZN j) U
      (fun y => g order y-fixed p y) i x z -> ZN i z <= e*(N (x-a))^+(p-i).
Proof.
have Ctail0 q : 0 <= Ctail q by rewrite /whitney_12_coefficient_constant !mulr_ge0 ?C0 ?ler0n ?exprn_ge0.
have [order neighbours] := @whitney_12_truncation_on_overlap R m A closed_A nonempty_A xi nearest S cover
  (fun q => Ctail q) Ctail0.
exists order=> p i ip a e Aa e0.
have K0 : 0 <= K i.
  rewrite /whitney_12_partition_constant; apply: sumr_ge0=> j _.
  by rewrite !mulr_ge0 ?V0 ?ler0n ?exprn_ge0.
pose F := (129:R)^+m*K i.
have F0 : 0 <= F by rewrite /F mulr_ge0 ?K0 ?exprn_ge0 ?ler0n.
have small_tail : exists b, forall q, (b <= q)%N -> F*((2:R)^+q)^-1 < e.
  have cvg : (fun q => (((2:R)^-1)^+q : R^o)) @ \oo --> (0:R).
    apply: cvg_expr; rewrite ger0_norm ?invr_ge0 ?ler0n //.
    by rewrite invf_lt1 ?ltr0n ?ltr1n.
  have cvg_F : (fun q => (F*((2:R)^+q)^-1 : R^o)) @ \oo --> (0:R).
    under eq_fun do rewrite -exprVn.
    rewrite -[0](@mulr0 R F); exact: cvgM (cvg_cst _) cvg.
  have [b _ eventually] := (@cvgrPdist_lt R R^o _ _ _ _ _).1 cvg_F e e0.
  exists b=> q large.
  have at_q := eventually q large.
  by rewrite /= sub0r normrN ger0_norm // mulr_ge0 ?invr_ge0 ?exprn_ge0 ?ler0n in at_q.
have [b small] := small_tail.
have bound_a : 0 <= N a+2 := addr_ge0 (real_seminorm_nonnegative hN.1 _) (ler0n R _).
pose c := Num.bound (N a+2).
have power_upper j : (j%:R : R) <= (2:R)^+j.
  elim: j => [|j ih]; first by rewrite expr0 ler01.
  rewrite -natr1 exprS; have exp1 : 1 <= (2:R)^+j by apply: exprn_ege1; rewrite ler1n.
  lra.
have radius c' : (c <= c')%N -> N a+2 < (2:R)^+c'.
  move=> large.
  have cast_le : (c%:R : R) <= c'%:R by rewrite ler_nat.
  exact: lt_le_trans (archi_boundP bound_a) (le_trans cast_le (power_upper c')).
pose threshold := maxn p (maxn b c).
have [d [d0 active_order]] := neighbours threshold.
exists (Num.min d (1/45)); split; first by rewrite lt_min d0 divr_gt0 ?ltr0n.
move=> x z Ux; rewrite lt_min=> /andP[xd xclose] z_diff.
have quarter : N (x-a) <= 1/4 by lra.
have [_ [near_x _]] := @whitney_nearest_geometry R m A nonempty_A xi nearest a x Aa Ux quarter.
pose Q := @whitney_12_centre_polynomial R m Y A P xi order.
pose Qp := P p \o xi.
have fixed_id : fixed p = whitney_extension Qp id partition.
  have same_on y : A y -> Qp y y = P p y y.
    move=> Ay; rewrite /Qp /=; congr (P p _ y).
    have bound := inner_nearest_minimal_law (nearest y) Ay.
    rewrite subrr inner_norm0 in bound.
    have zero := le_anti (andb_true_intro (conj bound (inner_norm_nonnegative IP (y-xi y)))).
    by move/eqP: zero; rewrite inner_norm_eq0 subr_eq0=> /eqP <-.
  apply: funext=> y.
  case: (pselect (A y))=> on_A.
  - by rewrite !whitney_extension_on // same_on.
  have Uy : U y by rewrite whitney_union_complement.
  have [G [chosen zero_G]] := norm_locally_finite_active_family
    (norm_partition_locally_finite (partition_family_partition partition)) Uy.
  have inactive (B : X -> PolynomialFunction E Y) (eta : X -> X) s : S s -> s \notin G ->
      whitney_summand B eta v s y = 0.
    by move=> Ss off; rewrite /whitney_summand (zero_G s Ss off) scale0r.
  by rewrite (whitney_extension_sum_law partition Uy chosen (inactive (P p) xi))
    (whitney_extension_sum_law partition Uy chosen (inactive Qp id)).
have exists_diff s : exists D : X -> Z i, S s -> forall y,
    has_norm_higher_differential N (fun j => ev j) (fun j => ZN j) setT
      (fun w => v s w *: (Q s w-Qp s w)) i y (D y).
  case: (pselect (S s))=> Ss; last by exists (fun _ => 0); move=> /Ss.
  have smooth := @whitney_difference_summand_class R m Y NY hNY _ (fun j => ev j) (fun j => ZN j)
    (fun j => hZ j) _ (fun j => ew j) (fun j => WN j) (fun j => hW j) A Q id S sigma v partition (Qp s) s Ss i.
  have [D [diff_D _]] := norm_class_higher_fields hN hNY (fun j => hZ j) smooth.
  by exists (D i)=> _ y; exact: diff_D i (leqnn i) y I.
have [D diff_D] := choice exists_diff.
pose step := K i*((2:R)^+b)^-1*(N (x-a))^+(p-i).
have step0 : 0 <= step.
  by rewrite /step !mulr_ge0 ?K0 ?invr_ge0 ?exprn_ge0 ?ler0n ?inner_norm_nonnegative.
have one_term s : s \in whitney_overlap_fset A S x -> ZN i (D s x) <= step.
  have finite_overlap := partition_ball_overlap_finite cover Ux.
  rewrite /whitney_overlap_fset (in_fset_set finite_overlap).
  move/set_mem=> active.
  have Ss : S s := active.1.
  have off_s : ~ A s.
    by move: (whitney_center_in_domain cover Ss); rewrite whitney_union_complement.
  pose q := order (dist s).
  have [threshold_q small_q _ _] := active_order a x s Aa Ux xd active.
  have p_q : (p <= q)%N := leq_trans (leq_maxl _ _) threshold_q.
  have b_q : (b <= q)%N := leq_trans (leq_maxl _ _) (leq_trans (leq_maxr _ _) threshold_q).
  have c_q : (c <= q)%N := leq_trans (leq_maxr _ _) (leq_trans (leq_maxr _ _) threshold_q).
  have xiA := inner_nearest_member_law (nearest s).
  have [_ [_ [xi_near _]]] := @whitney_overlap_geometry R m A closed_A nonempty_A xi nearest S cover a x s Aa Ux quarter active.
  have xi_bounded : N (xi s) <= (2:R)^+q.
    apply: le_trans _ (ltW (radius q c_q)).
    have -> : xi s = (xi s-a)+a by rewrite subrK.
    apply: le_trans (real_seminorm_triangle hN.1 _ _) _.
    by rewrite addrC lerD2l.
  have [ds0 dsh dsx dxs] := @whitney_12_tail_overlap_geometry R m A closed_A nonempty_A xi nearest S cover
    a x s Aa Ux quarter active.
  have near1 : N (x-xi s) <= 1.
    apply: le_trans dxs _.
    apply: le_trans (@ler_wpM2l R 15 (ler0n R _) _ _ dsx) _.
    apply: le_trans (@ler_wpM2l R 15 (ler0n R _) _ _ (@ler_wpM2l R 3 (ler0n R _) _ _ near_x)) _.
    have factor : 15*3 = (45:R) by ring.
    rewrite mulrA factor mulrC -ler_pdivlMr ?ltr0n //; exact: ltW xclose.
  have Qe : Q s = P q (xi s) by rewrite /Q /whitney_12_centre_polynomial; case: pselect.
  have actual := diff_D s Ss x.
  rewrite Qe /Qp /= in actual.
  have coefficients j : (p < j <= q)%N ->
      (opnorm (coefficient (P q (xi s)) j (xi s)-coefficient (P p (xi s)) j (xi s))%R <= (C q)%:E)%E.
    move=> /andP[pj jq].
    rewrite (polynomial_taylor_coefficient_above_degree (@pchar_num R) _
      (leq_ltn_trans (@degree p _ xiA) pj)) subr0.
    exact: (@compact_bound q _ j xiA xi_bounded jq).
  have open_U : forall y, U y -> norm_domain_interior N U y.
    exact: inner_open_norm_domain (whitney_union_open closed_A).
  have global_v j w (ji : (j <= i)%N) :
      has_norm_higher_differential N (fun l => ew l) (fun l => WN l) setT (v s) j x w ->
      WN j w <= V j/h x^+j.
    move=> diff_v.
    have restrict := (@norm_higher_differential_open_restriction R E R^o N abs hN hAbs
      _ (fun j => ew j) (fun j => WN j) (fun j => hW j) j setT U (v s)
      (fun _ _ => I) open_U x Ux w).1 diff_v.
    exact: (@derivative_v s x j w Ss Ux restrict).
  have term_bound := @whitney_12_summand_tail_bound R m Y NY hNY (v s) (P q (xi s)) (P p (xi s))
    (xi s) x p q i (dist x) (dist s) (h x) (C q) V (D s x)
    (andb_true_intro (conj ip p_q)) ds0 dsh dsx near1 dxs (C0 q) V0
    (@degree q _ xiA) (leq_trans (@degree p _ xiA) p_q)
    (fun j jp => esym (@compatible p q _ j xiA (andb_true_intro (conj jp p_q)))) coefficients
    (partition_family_global_smooth partition Ss i) global_v actual.
  apply: le_trans term_bound _.
  have two0 j : 0 < (2:R)^+j by rewrite exprn_gt0.
  have larger_power : (2:R)^+b <= 2^+q by apply: ler_weXn2l; rewrite ?ler1n.
  have small_b : Ctail q*dist s <= ((2:R)^+b)^-1.
    apply: le_trans (ltW small_q) _.
    by rewrite (@lef_pV2 R _ _ (two0 q) (two0 b)).
  apply: ler_pM; first exact: mulr_ge0 K0 (mulr_ge0 (Ctail0 q) (ltW ds0)).
  - exact: exprn_ge0 _ (real_seminorm_nonnegative hN.1 _).
  - exact: (@ler_wpM2l R _ K0 _ _ small_b).
  - by apply: lerXn2r; rewrite ?nnegrE ?inner_norm_nonnegative.
have [derivative bound] := @whitney_12_extension_difference_differential R m Y NY hNY A closed_A S sigma v
  cover partition Q Qp x i D step Ux step0 (fun s y Ss => diff_D s Ss y) one_term.
rewrite /whitney_12_variable_order_extension -/Q fixed_id in z_diff.
have same := norm_higher_differential_unique hN hNY (fun j => hZ j) z_diff derivative.
rewrite same; apply: le_trans bound _.
rewrite /step /F in small *; rewrite !mulrA.
apply: (@ler_wpM2r R _ (exprn_ge0 _ (real_seminorm_nonnegative hN.1 _))).
exact: ltW (small b (leqnn b)).
Qed.

End InfiniteExtensionLocalTail.
