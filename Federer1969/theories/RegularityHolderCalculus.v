(** Federer (1969), 5.2.15, pp. 554–558: the calculus of the local
    Hölder classes used in the induction of the proof on p. 558. For an
    open subset U of R^m and 0 < delta <= 1, the condition
    [is_holder_jet_class hC U g j delta] of 5.2.15(7) (g is of class j
    on U and h_delta(D^j g | K) < oo for every compact K in U) is
    stable under
    - agreement on U, sums, finite sums and bounded linear maps;
    - products of a real function and a vector valued one;
    - pairs into a product inner product space (1.7.11, p. 36);
    - composition F o u with a real function F of class j + 1 on an
      open subset of R^m x R^(n-m) x Hom(R^m, R^(n-m)) (3.1.11);
    and a map of class j + 1 satisfies the condition of order j. The
    order zero case reduces to local Hölder estimates on balls by
    [holder_constant_compact_local] (5.2.15, p. 558, last sentence);
    the induction uses [regularity_holder_jet_class_succ]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct InnerProductUP InnerNorm
  InnerNormInequalities NormDifferentialArithmetic
  InnerMetric HilbertFormCompactness ProductInner ScalarInnerProduct
  RealNormUP NormDifferentialUP NormClassOneUP NormRegularity
  NormRegularityOperations NormRegularityLinearMaps NormRegularityFiniteSum
  NormRegularityBilinear
  NormClassZeroTopology NormDifferentialConvexBound InnerConvex
  ContinuousMultilinearUP ContinuousMultilinearSealed RealPower
  RealPowerExponentOrder HolderConstant HolderConstantCalculus CoveringFamilyUP
  MetricClosedBalls SubmanifoldCompactChartExistence
  SobolevHilbertDifferential EllipticDifferentialHilbertInner
  EuclideanStiefelInnerSplitting HolderLocalCompact RegularityStatement
  RegularityJetPartials RegularityJetRecursion RegularityJetZero
  RegularityJetBounds RegularityLinearCalculus RegularityLinearStep.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityLocalLipschitz.
Variables (R : realType) (V W : lmodType R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNV : is_real_norm NV) (hNW : is_real_norm NW).

(** Source for [regularity_class_one_local_lipschitz]: Federer 3.1.1,
    p. 210, and the mean value estimate 2.2.7, p. 64: a map of class 1
    on A is Lipschitzian on a ball about each point of A. *)
Lemma regularity_class_one_local_lipschitz (A : set V) (F : V -> W) a :
  norm_class hNV hNW A F 1 -> A a ->
  exists r L : R, 0 < r /\ 0 <= L /\ (forall z, NV (z - a) < r -> A z) /\
    forall z z', NV (z - a) < r -> NV (z' - a) < r ->
      NW (F z - F z') <= L * NV (z - z').
Proof.
move=> hF ha.
have [D hD] := (norm_class_firstP hNV hNW A F).1 hF.
have [[r0 [hr0 hA0]] _] := norm_class_one_zero hD ha.
have [d [hd hc]] := norm_class_one_continuity hD ha ltr01.
have [Ca [hCa hCb]] :=
  norm_differential_bounded (norm_class_one_differential hD ha).
pose r := Num.min r0 d.
have hr : 0 < r by rewrite lt_min hr0 hd.
have hza z : a + (z - a) = z by rewrite addrC subrK.
have hball z : NV (z - a) < r -> A z.
  move=> hz; rewrite -(hza z); apply: hA0.
  by apply: lt_le_trans hz _; rewrite ge_min lexx.
exists r, (Ca + 1); split=> //; split; first by rewrite addr_ge0.
split=> //.
apply: (@norm_differential_convex_bound R V W NV NW hNV hNW A
  [set z | NV (z - a) < r] F (Ca + 1) (@regularity_norm_ball_convex R V NV
  hNV a r)); first by rewrite addr_ge0.
move=> z hz; exists (D z); split.
  exact: (norm_class_one_differential hD (hball z hz)).
move=> v.
have hzd : NV (z - a) < d by apply: lt_le_trans hz _; rewrite ge_min lexx orbT.
have hcz := hc (z - a); rewrite hza in hcz.
have hdv := hcz (hball z hz) hzd v.
have -> : D z v = D a v + (D z - D a) v.
  by rewrite [(D z - D a) v]/= addrC subrK.
apply: le_trans (real_seminorm_triangle hNW.1 _ _) _.
rewrite mulrDl mul1r; apply: lerD; first exact: hCb.
by rewrite mul1r in hdv.
Qed.
End RegularityLocalLipschitz.

Section RegularityHolderNear.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NW := (inner_norm hC).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation T := (inner_metric_space hX).
Local Notation TW := (inner_metric_space hC).
Local Notation J := (regularity_jet hC).
Local Notation len j z := (@regularity_jet_length R m W C hC j z).

(** Source for [regularity_holder_near]: Federer 5.2.15, p. 558: a
    Hölder condition with exponent delta on a ball about each point of
    U, the ball lying in U. *)
Definition regularity_holder_near (U : set X) (g : X -> W) (delta : R) :=
  forall b, U b -> exists r c : R, 0 < r /\ 0 <= c /\
    (forall x, NX (x - b) < r -> U x) /\
    forall x y, NX (x - b) < r -> NX (y - b) < r ->
      NW (g x - g y) <= c * real_power (NX (x - y)) delta.

(** Source for [regularity_holder_jet_zero_near]: Federer 5.2.15(7),
    p. 554, order zero, and p. 558: on an open set U the condition of
    order zero means class 0 and local Hölder conditions on balls. *)
Lemma regularity_holder_jet_zero_near (U : set X) (g : X -> W)
    (delta : R) :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  is_holder_jet_class hC U g 0 delta <->
    norm_class GX GW U g 0 /\ regularity_holder_near U g delta.
Proof.
move=> hU hd; split.
  move=> [hcl [B [hB [hLen hK]]]]; split=> // b hb.
  have [r0 [hr0 hA0]] := hU b hb.
  pose r := r0 / 2.
  have hr : 0 < r by rewrite divr_gt0.
  have hrr0 : r < r0 by rewrite ltr_pdivrMr // ltr_pMr // ltr1n.
  have hza z : b + (z - b) = z by rewrite addrC subrK.
  have hKU : metric_closed_ball (b : T) r `<=` U.
    move=> z hz; rewrite -(hza z); apply: hA0.
    apply: le_lt_trans hrr0.
    by move: hz; rewrite /metric_closed_ball /= inner_metric_distanceE
      -opprB inner_normN.
  have hKc : compact (metric_closed_ball (b : T) r).
    exact: (@euclidean_inner_closed_ball_compact R m b r).
  have [[hc0 hbd] _] := holder_constant_finite_value (hK _ hKc hKU).
  set c := fine _ in hc0 hbd.
  have hin z : NX (z - b) < r -> metric_closed_ball (b : T) r z.
    move=> hz; rewrite /metric_closed_ball /= inner_metric_distanceE
      -opprB inner_normN.
    exact: ltW.
  exists r, c; split=> //; split=> //; split.
    by move=> z hz; exact: hKU (hin z hz).
  move=> x y hx hy.
  have h := hbd x y (hin x hx) (hin y hy).
  rewrite !inner_metric_distanceE hLen in h.
  have hxy := @regularity_jet_zero_length R m W C hC U g x y hcl
    (hKU _ (hin x hx)) (hKU _ (hin y hy)).
  by rewrite -hxy.
move=> [hcl hnear].
apply: regularity_holder_jet_zero_local=> // b hb.
have [r [c [hr [hc [hrU hbd]]]]] := hnear b hb.
exists r; split=> //.
apply: le_lt_trans (ltry c).
apply: holder_constant_least_finite; split=> // x y hx hy.
rewrite !inner_metric_distanceE.
apply: hbd.
  by move: hx; rewrite /metric_open_ball /= inner_metric_distanceE
    -opprB inner_normN.
by move: hy; rewrite /metric_open_ball /= inner_metric_distanceE
  -opprB inner_normN.
Qed.
End RegularityHolderNear.

Section RegularityHolderClass.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NW := (inner_norm hC).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation HC U g j delta := (is_holder_jet_class hC U g j delta).
Local Notation near := (@regularity_holder_near R m W C hC).
Local Notation Dp := (regularity_partial hC).

Let lt_min2 (a r1 r2 : R) : a < Num.min r1 r2 -> a < r1 /\ a < r2.
Proof. by rewrite lt_min=> /andP. Qed.

(** Source for [regularity_holder_near_agree]: Federer 5.2.1, p. 532:
    the local Hölder conditions only concern the values on U. *)
Lemma regularity_holder_near_agree (U : set X) (g g' : X -> W) delta :
  (forall x, U x -> g x = g' x) -> near U g delta -> near U g' delta.
Proof.
move=> hgg hn b hb; have [r [c [hr [hc [hrU hbd]]]]] := hn b hb.
exists r, c; split=> //; split=> //; split=> // x y hx hy.
by rewrite -(hgg x (hrU x hx)) -(hgg y (hrU y hy)); exact: hbd.
Qed.

(** Source for [regularity_holder_near_add]: Federer 5.2.1, p. 532,
    h_delta(f + g) <= h_delta(f) + h_delta(g) on balls. *)
Lemma regularity_holder_near_add (U : set X) (g1 g2 : X -> W) delta :
  near U g1 delta -> near U g2 delta ->
  near U (fun x => g1 x + g2 x) delta.
Proof.
move=> hn1 hn2 b hb.
have [r1 [c1 [hr1 [hc1 [hU1 hb1]]]]] := hn1 b hb.
have [r2 [c2 [hr2 [hc2 [hU2 hb2]]]]] := hn2 b hb.
exists (Num.min r1 r2), (c1 + c2); split; first by rewrite lt_min hr1 hr2.
split; first exact: addr_ge0.
split; first by move=> z /lt_min2 [hz _]; exact: hU1.
move=> x y /lt_min2 [hx1 hx2] /lt_min2 [hy1 hy2].
have -> : g1 x + g2 x - (g1 y + g2 y) = (g1 x - g1 y) + (g2 x - g2 y).
  by rewrite opprD addrACA.
apply: le_trans (inner_norm_triangle hC _ _) _.
by rewrite mulrDl; apply: lerD; [exact: hb1|exact: hb2].
Qed.

(** Source for [regularity_holder_near_class_one]: Federer 3.1.1,
    p. 210, and 2.2.7, p. 64: a map of class 1 is locally Lipschitzian,
    hence satisfies local Hölder conditions with 0 < delta <= 1. *)
Lemma regularity_holder_near_class_one (U : set X) (g : X -> W) delta :
  0 < delta -> delta <= 1 -> norm_class GX GW U g 1 -> near U g delta.
Proof.
move=> hd hd1 hg b hb.
have [r [L [hr [hL [hrU hbd]]]]] :=
  regularity_class_one_local_lipschitz hg hb.
exists (Num.min r (1 / 2)), L; split; first by rewrite lt_min hr; lra.
split=> //; split; first by move=> z /lt_min2 [hz _]; exact: hrU.
move=> x y /lt_min2 [hx hx2] /lt_min2 [hy hy2].
apply: le_trans (hbd x y hx hy) _; apply: ler_wpM2l=> //.
have hd0 : 0 <= NX (x - y) := inner_norm_nonnegative hX _.
have hxy : NX (x - y) <= 1.
  have -> : x - y = (x - b) + (b - y) by rewrite addrA subrK.
  apply: le_trans (inner_norm_triangle hX _ _) _.
  rewrite -[b - y]opprB inner_normN; lra.
apply: le_trans _ (real_power_exponent_order_below_one hd0 hxy hd hd1).
by rewrite real_power_one_exponent.
Qed.

(** Source for [regularity_holder_class_agree]: Federer 5.2.15(7),
    p. 554: the condition depends only on the values on U. *)
Lemma regularity_holder_class_agree (U : set X) (g g' : X -> W) j delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  (forall x, U x -> g x = g' x) -> HC U g j delta -> HC U g' j delta.
Proof.
move=> hU hd; elim: j g g'=> [|j ih] g g' hgg.
  move=> /(@regularity_holder_jet_zero_near R m W C hC _ _ _ hU hd) [hcl hn].
  apply/(@regularity_holder_jet_zero_near R m W C hC _ _ _ hU hd); split.
    exact: norm_class_domain_agreement hgg hcl.
  exact: regularity_holder_near_agree hgg hn.
move=> /regularity_holder_jet_class_succ [hg1 hDi].
apply/regularity_holder_jet_class_succ; split.
  exact: norm_class_domain_agreement hgg hg1.
move=> i; apply: ih (hDi i)=> x hx.
exact: (@regularity_partial_agree R m W C hC U g g' i x hgg hg1 hx).
Qed.

(** Source for [regularity_holder_class_add]: Federer 5.2.15, p. 558,
    with 3.1.11, p. 221: sums satisfy the condition of order j. *)
Lemma regularity_holder_class_add (U : set X) (g1 g2 : X -> W) j delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  HC U g1 j delta -> HC U g2 j delta -> HC U (fun x => g1 x + g2 x) j delta.
Proof.
move=> hU hd; elim: j g1 g2=> [|j ih] g1 g2.
  move=> /(@regularity_holder_jet_zero_near R m W C hC _ _ _ hU hd) [hc1 hn1]
    /(@regularity_holder_jet_zero_near R m W C hC _ _ _ hU hd) [hc2 hn2].
  apply/(@regularity_holder_jet_zero_near R m W C hC _ _ _ hU hd); split.
    exact: norm_class_add hc1 hc2.
  exact: regularity_holder_near_add hn1 hn2.
move=> /regularity_holder_jet_class_succ [h11 hD1]
  /regularity_holder_jet_class_succ [h21 hD2].
apply/regularity_holder_jet_class_succ; split.
  exact: norm_class_add h11 h21.
move=> i.
apply: (regularity_holder_class_agree hU hd _ (ih _ _ (hD1 i) (hD2 i))).
move=> x hx.
have [L1 [hL1 he1]] := regularity_partial_first_class (leqnn 1) h11 hx.
have [L2 [hL2 he2]] := regularity_partial_first_class (leqnn 1) h21 hx.
rewrite (regularity_partial_first i (norm_differential_add GW hL1 hL2)).
by rewrite hom_addE he1 he2.
Qed.

(** Source for [regularity_holder_class_of_class]: Federer 3.1.11,
    p. 221, and 5.2.1, p. 532: a map of class j + 1 satisfies the
    condition of order j for 0 < delta <= 1. *)
Lemma regularity_holder_class_of_class (U : set X) (g : X -> W) j delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  delta <= 1 -> norm_class GX GW U g j.+1 -> HC U g j delta.
Proof.
move=> hU hd hd1; elim: j g=> [|j ih] g hg.
  apply/(@regularity_holder_jet_zero_near R m W C hC _ _ _ hU hd); split.
    exact: norm_class_lower hg.
  exact: regularity_holder_near_class_one.
apply/regularity_holder_jet_class_succ; split.
  exact: norm_class_lower hg.
by move=> i; apply: ih; exact: regularity_class_partial.
Qed.

(** Source for [regularity_holder_class_lower]: Federer 5.2.15, p. 558:
    the condition of order j + 1 implies that of order j when
    0 < delta <= 1. *)
Lemma regularity_holder_class_lower (U : set X) (g : X -> W) j delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  delta <= 1 -> HC U g j.+1 delta -> HC U g j delta.
Proof.
move=> hU hd hd1; elim: j g=> [|j ih] g.
  move=> /regularity_holder_jet_class_succ [hg1 _].
  apply/(@regularity_holder_jet_zero_near R m W C hC _ _ _ hU hd); split.
    exact: norm_class_lower hg1.
  exact: regularity_holder_near_class_one.
move=> /regularity_holder_jet_class_succ [hg1 hD].
apply/regularity_holder_jet_class_succ; split=> // i; exact: ih.
Qed.

(** Source for [regularity_holder_class_constant]: Federer 3.1.11,
    p. 221: constant maps satisfy the condition of every order. *)
Lemma regularity_holder_class_constant (U : set X) (c : W) j delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  delta <= 1 -> HC U (fun _ => c) j delta.
Proof.
move=> hU hd hd1; apply: (regularity_holder_class_of_class hU hd hd1).
exact: (@norm_class_constant R X W NX NW GX GW U c j.+1 hU).
Qed.

(** Source for [regularity_holder_class_sum]: Federer 5.2.15, p. 558:
    finite sums satisfy the condition of order j. *)
Lemma regularity_holder_class_sum (I : Type) (r : seq I) (U : set X)
    (f : I -> X -> W) j delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  delta <= 1 -> (forall i, HC U (f i) j delta) ->
  HC U (fun x => \sum_(i <- r) f i x) j delta.
Proof.
move=> hU hd hd1 hf; elim: r=> [|i r ih].
  apply: (regularity_holder_class_agree hU hd _
    (regularity_holder_class_constant 0 j hU hd hd1)).
  by move=> x _; rewrite big_nil.
apply: (regularity_holder_class_agree hU hd _
  (regularity_holder_class_add hU hd (hf i) ih)).
by move=> x _; rewrite big_cons.
Qed.
End RegularityHolderClass.

Section RegularityHolderClassTwo.
Variables (R : realType) (m : nat) (W1 W2 : lmodType R).
Variables (C1 : W1 -> W1 -> R) (C2 : W2 -> W2 -> R).
Hypotheses (hC1 : is_inner_product C1) (hC2 : is_inner_product C2).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation N1 := (inner_norm hC1).
Local Notation N2 := (inner_norm hC2).
Local Notation hP := (product_inner_productP hC1 hC2).
Local Notation NP := (inner_norm hP).

(** Source for [regularity_holder_near_linear]: Federer 5.2.1,
    p. 532: a bounded linear map multiplies Hölder constants by its
    norm. *)
Lemma regularity_holder_near_linear (U : set X) (g : X -> W1)
    (L : Hom W1 W2) delta :
  norm_bounded_linear N1 N2 L ->
  @regularity_holder_near R m W1 C1 hC1 U g delta ->
  @regularity_holder_near R m W2 C2 hC2 U (fun x => L (g x)) delta.
Proof.
move=> [CL [hCL hLb]] hn b hb; have [r [c [hr [hc [hrU hbd]]]]] := hn b hb.
exists r, (CL * c); split=> //; split; first exact: mulr_ge0.
split=> // x y hx hy.
rewrite -regularity_hom_valueB; apply: le_trans (hLb _) _.
by rewrite -mulrA; apply: ler_wpM2l=> //; exact: hbd.
Qed.

(** Source for [regularity_holder_class_linear]: Federer 5.2.15,
    p. 558, with 3.1.11, p. 221: bounded linear images satisfy the
    condition of order j. *)
Lemma regularity_holder_class_linear (U : set X) (g : X -> W1)
    (L : Hom W1 W2) j delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  norm_bounded_linear N1 N2 L ->
  is_holder_jet_class hC1 U g j delta ->
  is_holder_jet_class hC2 U (fun x => L (g x)) j delta.
Proof.
move=> hU hd hL; elim: j g=> [|j ih] g.
  move=> /(@regularity_holder_jet_zero_near R m W1 C1 hC1 _ _ _ hU hd)
    [hcl hn].
  apply/(@regularity_holder_jet_zero_near R m W2 C2 hC2 _ _ _ hU hd); split.
    exact: (@norm_class_postcompose_linear R X W1 W2 NX N1 N2 GX
      (inner_norm_real_norm hC1) (inner_norm_real_norm hC2) U g L 0 hL hcl).
  exact: regularity_holder_near_linear hL hn.
move=> /regularity_holder_jet_class_succ [hg1 hD].
apply/regularity_holder_jet_class_succ; split.
  exact: (@norm_class_postcompose_linear R X W1 W2 NX N1 N2 GX
    (inner_norm_real_norm hC1) (inner_norm_real_norm hC2) U g L 1 hL hg1).
move=> i; apply: (regularity_holder_class_agree hU hd _ (ih _ (hD i))).
move=> x hx.
by rewrite (@regularity_partial_hom R m W1 W2 C1 C2 hC1 hC2 U g L i x hL
  hg1 hx).
Qed.

(** Source for [regularity_pair_left]: the injection a |-> (a, 0) of
    Federer 1.7.11, p. 36. *)
Definition regularity_pair_left : Hom W1 (W1 * W2)%type.
Proof.
apply: (@HomMap R W1 (W1 * W2)%type (fun a => (a, 0))).
apply/asboolP=> c a b.
change ((c *: a + b, (0 : W2)) = (c *: a + b, c *: (0 : W2) + 0)).
by rewrite scaler0 addr0.
Defined.

(** Source for [regularity_pair_right]: the injection b |-> (0, b) of
    Federer 1.7.11, p. 36. *)
Definition regularity_pair_right : Hom W2 (W1 * W2)%type.
Proof.
apply: (@HomMap R W2 (W1 * W2)%type (fun b => (0, b))).
apply/asboolP=> c a b.
change (((0 : W1), c *: a + b) = (c *: (0 : W1) + 0, c *: a + b)).
by rewrite scaler0 addr0.
Defined.

(** Source for [regularity_pair_left_bounded]: Federer 1.7.11, p. 36:
    |(a, 0)| = |a|. *)
Lemma regularity_pair_left_bounded :
  norm_bounded_linear N1 NP regularity_pair_left.
Proof.
exists 1; split=> // a; rewrite mul1r le_eqVlt; apply/orP; left; apply/eqP.
apply: inner_norm_value; first exact: inner_norm_nonnegative.
rewrite product_innerE /= inner_norm_sqr.
have h0 := inner_norm_sqr hC2 0; rewrite inner_norm0 expr0n /= in h0.
by rewrite -h0 addr0.
Qed.

(** Source for [regularity_pair_right_bounded]: Federer 1.7.11, p. 36:
    |(0, b)| = |b|. *)
Lemma regularity_pair_right_bounded :
  norm_bounded_linear N2 NP regularity_pair_right.
Proof.
exists 1; split=> // b; rewrite mul1r le_eqVlt; apply/orP; left; apply/eqP.
apply: inner_norm_value; first exact: inner_norm_nonnegative.
rewrite product_innerE /= inner_norm_sqr.
have h0 := inner_norm_sqr hC1 0; rewrite inner_norm0 expr0n /= in h0.
by rewrite -h0 add0r.
Qed.

End RegularityHolderClassTwo.

Section RegularityHolderPair.
Variables (R : realType) (m : nat) (W1 W2 : lmodType R).
Variables (C1 : W1 -> W1 -> R) (C2 : W2 -> W2 -> R).
Hypotheses (hC1 : is_inner_product C1) (hC2 : is_inner_product C2).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation hP := (product_inner_productP hC1 hC2).

(** Source for [regularity_holder_class_pair]: Federer 1.7.11, p. 36,
    and 5.2.15, p. 558: pairs satisfy the condition of order j. *)
Lemma regularity_holder_class_pair (U : set X) (g1 : X -> W1)
    (g2 : X -> W2) j delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  delta <= 1 ->
  is_holder_jet_class hC1 U g1 j delta ->
  is_holder_jet_class hC2 U g2 j delta ->
  is_holder_jet_class hP U (fun x => (g1 x, g2 x)) j delta.
Proof.
move=> hU hd hd1 h1 h2.
have hl := @regularity_holder_class_linear R m W1 (W1 * W2)%type C1 _ hC1 hP
  U g1 _ j delta hU hd (regularity_pair_left_bounded hC1 hC2) h1.
have hr := @regularity_holder_class_linear R m W2 (W1 * W2)%type C2 _ hC2 hP
  U g2 _ j delta hU hd (regularity_pair_right_bounded hC1 hC2) h2.
apply: (regularity_holder_class_agree hU hd _
  (regularity_holder_class_add hU hd hl hr)).
move=> x _.
change ((g1 x + 0, 0 + g2 x) = (g1 x, g2 x)).
by rewrite addr0 add0r.
Qed.
End RegularityHolderPair.

Section RegularityHolderScalar.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NW := (inner_norm hC).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation hS := (scalar_inner_productP R).
Local Notation GSi := (inner_norm_real_norm hS).

Let lt_min2 (a r1 r2 : R) : a < Num.min r1 r2 -> a < r1 /\ a < r2.
Proof. by rewrite lt_min=> /andP. Qed.

(** Source for [regularity_holder_near_scalar]: Federer 5.2.1, p. 532:
    products of locally bounded maps with local Hölder conditions
    satisfy local Hölder conditions. *)
Lemma regularity_holder_near_scalar (U : set X) (u : X -> R^o)
    (h : X -> W) delta :
  0 < delta -> @regularity_holder_near R m R^o _ hS U u delta ->
  @regularity_holder_near R m W C hC U h delta ->
  @regularity_holder_near R m W C hC U (fun x => u x *: h x) delta.
Proof.
move=> hd hnu hnh b hb.
have [r1 [c1 [hr1 [hc1 [hU1 hb1]]]]] := hnu b hb.
have [r2 [c2 [hr2 [hc2 [hU2 hb2]]]]] := hnh b hb.
set r := Num.min r1 r2.
have hr : 0 < r by rewrite lt_min hr1 hr2.
set Mu := `|u b| + c1 * real_power r delta.
set Mh := NW (h b) + c2 * real_power r delta.
have hP0 : 0 <= real_power r delta := real_power_nonnegative r delta.
have hMu0 : 0 <= Mu by rewrite addr_ge0 // mulr_ge0.
have hMh0 : 0 <= Mh by rewrite addr_ge0 ?inner_norm_nonnegative // mulr_ge0.
have hbb : NX (b - b) < r by rewrite subrr inner_norm0.
have hpow z : NX (z - b) < r ->
    real_power (NX (z - b)) delta <= real_power r delta.
  move=> hz; apply: real_power_monotone=> //; last exact: ltW.
  exact: inner_norm_nonnegative.
have hMu z : NX (z - b) < r -> `|u z| <= Mu.
  move=> hz; have [hz1 _] := lt_min2 hz; have [hb1' _] := lt_min2 hbb.
  have := hb1 z b hz1 hb1'; rewrite scalar_inner_normE=> hzb.
  have -> : u z = u b + (u z - u b) by rewrite addrC subrK.
  apply: le_trans (ler_normD _ _) _; rewrite lerD2l.
  by apply: le_trans hzb _; apply: ler_wpM2l=> //; exact: hpow.
have hMh z : NX (z - b) < r -> NW (h z) <= Mh.
  move=> hz; have [_ hz2] := lt_min2 hz; have [_ hb2'] := lt_min2 hbb.
  have hzb := hb2 z b hz2 hb2'.
  have -> : h z = h b + (h z - h b) by rewrite addrC subrK.
  apply: le_trans (inner_norm_triangle hC _ _) _; rewrite lerD2l.
  by apply: le_trans hzb _; apply: ler_wpM2l=> //; exact: hpow.
exists r, (Mu * c2 + c1 * Mh); split=> //.
split; first by rewrite addr_ge0 // mulr_ge0.
split; first by move=> z /lt_min2 [hz _]; exact: hU1.
move=> x y hx hy.
have [hx1 hx2] := lt_min2 hx; have [hy1 hy2] := lt_min2 hy.
have -> : u x *: h x - u y *: h y = u x *: (h x - h y) + (u x - u y) *: h y.
  by rewrite scalerBr scalerBl addrA subrK.
apply: le_trans (inner_norm_triangle hC _ _) _.
rewrite !inner_normZ mulrDl; apply: lerD.
  rewrite -mulrA; apply: ler_pM=> //; first exact: inner_norm_nonnegative.
    exact: hMu.
  exact: hb2.
rewrite mulrAC; apply: ler_pM=> //; first exact: inner_norm_nonnegative.
  by have := hb1 x y hx1 hy1; rewrite scalar_inner_normE.
exact: hMh.
Qed.

(** Source for [regularity_holder_class_scalar]: Federer 5.2.15,
    p. 558, with the product rule of 3.1.11, p. 222: u h satisfies
    the condition of order j if u and h do. *)
Lemma regularity_holder_class_scalar (U : set X) (u : X -> R^o)
    (h : X -> W) j delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  delta <= 1 -> is_holder_jet_class hS U u j delta ->
  is_holder_jet_class hC U h j delta ->
  is_holder_jet_class hC U (fun x => u x *: h x) j delta.
Proof.
move=> hU hd hd1; elim: j u h=> [|j ih] u h.
  move=> /(@regularity_holder_jet_zero_near R m R^o _ hS _ _ _ hU hd)
    [hcu hnu] /(@regularity_holder_jet_zero_near R m W C hC _ _ _ hU hd)
    [hch hnh].
  apply/(@regularity_holder_jet_zero_near R m W C hC _ _ _ hU hd); split.
    apply: norm_class_scalar_product hch.
    exact: (regularity_scalar_class GX U u 0).1 hcu.
  exact: regularity_holder_near_scalar.
move=> hu hh.
move: (hu) => /regularity_holder_jet_class_succ [hu1 hDu].
move: (hh) => /regularity_holder_jet_class_succ [hh1 hDh].
apply/regularity_holder_jet_class_succ; split.
  apply: norm_class_scalar_product hh1.
  exact: (regularity_scalar_class GX U u 1).1 hu1.
move=> i.
have hA := ih _ _ (hDu i) (regularity_holder_class_lower hU hd hd1 hh).
have hB := ih _ _ (regularity_holder_class_lower hU hd hd1 hu) (hDh i).
apply: (regularity_holder_class_agree hU hd _
  (regularity_holder_class_add hU hd hA hB)).
move=> x hx.
by rewrite (@regularity_partial_product R m W C hC U u h i x hu1 hh1 hx).
Qed.
End RegularityHolderScalar.
