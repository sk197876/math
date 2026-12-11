(** Federer (1969), 4.2.11, pp. 408–409: a chart of the lines through
    the origin of R^(m+1) by orthogonal projections onto R^m. Federer's
    proof parametrises the (n-m) dimensional planes containing V by the
    unit sphere S of an (m+1) dimensional subspace. Here these lines are
    parametrised by v in R^m: the projection q(v) in O*(m+1,m) is the
    composite of the Householder reflection H(v) in the hyperplane
    orthogonal to c(v) = (v,-1) and the omission of the last coordinate;
    its kernel is the line spanned by g(v) = (2v,|v|^2-1), the inverse
    stereographic image of v, and every line through 0 arises. The map
    q is continuous, so that the incidence sets of the proof become
    continuous preimages of the Suslin sets of 2.10.5. This file is a
    supporting construction; it states no printed assertion. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals topology num_normedtype
  pseudometric_normed_Zmodule normed_module ring lra.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerProductUP InnerMetric InnerNormedTopology
  CoordinateProjection AdjointUP Hom HomSpaceTopology
  OrthogonalInjectionSpaces EuclideanProjectionSpace EuclideanProjectionMetric
  EuclideanCoordinateTopology IsotropyGroupTopology HomInner
  EuclideanOrthogonalInvariantMeasures.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.

Section ReflectionChart.
Variable R : realType.
Variable m : nat.
Local Notation V := (R_n R m).
Local Notation W := (R_n R m.+1).
Local Notation dot := (@euclidean_inner_product R _).

(** Source for [chart_normal]: the normal c(v) = (v,-1) of the
    reflection, supporting Federer 4.2.11, p. 409. *)
Definition chart_normal (v : V) : W :=
  [ffun i => if unlift ord_max i is Some j then v j else -1].

(** Source for [chart_scale]: the number 1+|v|^2 = |c(v)|^2,
    supporting Federer 4.2.11, p. 409. *)
Definition chart_scale (v : V) : R := 1 + dot v v.

(** Source for [chart_reflection_fun]: the Householder reflection
    H(v)(x) = x - 2 (c.x)/|c|^2 c, supporting Federer 4.2.11, p. 409. *)
Definition chart_reflection_fun (v : V) (x : W) : W :=
  x - (2 * dot (chart_normal v) x / chart_scale v) *: chart_normal v.

(** Source for [chart_drop_fun]: omission of the last coordinate,
    supporting Federer 4.2.11, p. 409. *)
Definition chart_drop_fun (z : W) : V := [ffun j => z (lift ord_max j)].

(** Source for [chart_extend_fun]: the adjoint y |-> (y,0) of the
    omission, supporting Federer 4.2.11, p. 409. *)
Definition chart_extend_fun (y : V) : W :=
  [ffun i => if unlift ord_max i is Some j then y j else 0].

(** Source for [chart_generator]: g(v) = (2v,|v|^2-1), supporting
    Federer 4.2.11, p. 409. *)
Definition chart_generator (v : V) : W :=
  [ffun i => if unlift ord_max i is Some j then 2 * v j else dot v v - 1].

Lemma chart_sum_split (F : 'I_m.+1 -> R) :
  \sum_i F i = \sum_(j : 'I_m) F (lift ord_max j) + F ord_max.
Proof.
rewrite big_ord_recr /=; congr (_ + _); apply: eq_bigr=> j _.
by congr F; apply: val_inj; rewrite /= /bump leqNgt ltn_ord.
Qed.

Lemma chart_unlift_lift (j : 'I_m) : unlift ord_max (lift ord_max j) = Some j.
Proof. exact: liftK. Qed.

Lemma chart_unlift_max : unlift (@ord_max m) ord_max = None.
Proof. exact: unlift_none. Qed.

Lemma chart_scale_gt0 v : 0 < chart_scale v.
Proof.
by rewrite /chart_scale ltr_pwDl // euclidean_inner_nonnegative.
Qed.

Lemma chart_normal_dot v : dot (chart_normal v) (chart_normal v) = chart_scale
  v.
Proof.
rewrite /euclidean_inner_product chart_sum_split !ffunE chart_unlift_max.
rewrite /chart_scale addrC mulrNN mulr1; congr (_ + _).
by apply: eq_bigr=> j _; rewrite !ffunE chart_unlift_lift.
Qed.

Lemma chart_dotDr (x y z : W) : dot x (y + z) = dot x y + dot x z.
Proof.
rewrite /euclidean_inner_product -big_split /=; apply: eq_bigr=> i _.
by rewrite ffunE mulrDr.
Qed.

Lemma chart_dotZr (x y : W) a : dot x (a *: y) = a * dot x y.
Proof.
rewrite /euclidean_inner_product mulr_sumr; apply: eq_bigr=> i _.
by rewrite ffunE mulrCA.
Qed.

Lemma chart_dotNr (x y : W) : dot x (- y) = - dot x y.
Proof. by rewrite -scaleN1r chart_dotZr mulN1r. Qed.

Lemma chart_dotBr (x y z : W) : dot x (y - z) = dot x y - dot x z.
Proof. by rewrite chart_dotDr chart_dotNr. Qed.

Lemma chart_dotC (x y : W) : dot x y = dot y x.
Proof. exact: euclidean_inner_symmetric. Qed.

Lemma chart_dotDl (x y z : W) : dot (y + z) x = dot y x + dot z x.
Proof. by rewrite chart_dotC chart_dotDr !(chart_dotC x). Qed.

Lemma chart_dotZl (x y : W) a : dot (a *: y) x = a * dot y x.
Proof. by rewrite chart_dotC chart_dotZr chart_dotC. Qed.

Lemma chart_dotBl (x y z : W) : dot (y - z) x = dot y x - dot z x.
Proof. by rewrite chart_dotC chart_dotBr !(chart_dotC x). Qed.

Local Notation c := chart_normal.
Local Notation s := chart_scale.
Local Notation H := chart_reflection_fun.

Lemma chart_reflection_linear v : linear (H v).
Proof.
move=> a x y; rewrite /chart_reflection_fun chart_dotDr chart_dotZr.
apply/ffunP=> i; rewrite !ffunE /GRing.scale /=; ring.
Qed.

Lemma chart_reflection_dot v x y : dot (H v x) y =
  dot x y - 2 * dot (c v) x * dot (c v) y / s v.
Proof. by rewrite /chart_reflection_fun chart_dotBl chart_dotZl; ring. Qed.

Lemma chart_reflection_symmetric v x y : dot (H v x) y = dot x (H v y).
Proof.
rewrite chart_reflection_dot [RHS]chart_dotC chart_reflection_dot.
by rewrite (chart_dotC y); ring.
Qed.

Lemma chart_reflection_normal_dot v x : dot (c v) (H v x) = - dot (c v) x.
Proof.
rewrite chart_dotC chart_reflection_dot chart_dotC chart_normal_dot.
have hs := chart_scale_gt0 v; field; exact: lt0r_neq0.
Qed.

Lemma chart_reflectionK v x : H v (H v x) = x.
Proof.
rewrite {1}/chart_reflection_fun chart_reflection_normal_dot.
rewrite /chart_reflection_fun mulrN mulNr scaleNr opprK.
by rewrite subrK.
Qed.

Lemma chart_reflection_isometric v x y : dot (H v x) (H v y) = dot x y.
Proof. by rewrite chart_reflection_symmetric chart_reflectionK. Qed.

HB.instance Definition _ v := GRing.isLinear.Build R W W *:%R (H v)
  (chart_reflection_linear v).

Lemma chart_drop_linear : linear chart_drop_fun.
Proof. by move=> a x y; apply/ffunP=> j; rewrite !ffunE. Qed.

HB.instance Definition _ := GRing.isLinear.Build R W V *:%R chart_drop_fun
  chart_drop_linear.

Lemma chart_extend_linear : linear chart_extend_fun.
Proof.
move=> a x y; apply/ffunP=> i; rewrite !ffunE.
  by case: (unlift ord_max i)=> [j|]; rewrite ?ffunE //= /GRing.scale /=
    ?mulr0 ?addr0.
Qed.

HB.instance Definition _ := GRing.isLinear.Build R V W *:%R chart_extend_fun
  chart_extend_linear.

(** Source for [chart_last]: the last coordinate vector of R^(m+1),
    supporting Federer 4.2.11, p. 409. *)
Definition chart_last : W := [ffun i => (i == ord_max)%:R].

Lemma chart_drop_extend y : chart_drop_fun (chart_extend_fun y) = y.
Proof. by apply/ffunP=> j; rewrite !ffunE chart_unlift_lift. Qed.

Lemma chart_decompose z :
  z = chart_extend_fun (chart_drop_fun z) + z ord_max *: chart_last.
Proof.
apply/ffunP=> i; rewrite !ffunE.
case: (unliftP ord_max i)=> [j ->|->].
- rewrite ffunE.
  have -> : (lift ord_max j == ord_max) = false.
    by apply/negbTE; rewrite eq_sym; exact: neq_lift.
  by rewrite /GRing.scale /= mulr0 addr0.
- by rewrite eqxx /GRing.scale /= mulr1 add0r.
Qed.

Lemma chart_extend_dot (y y' : V) :
  dot (chart_extend_fun y) (chart_extend_fun y') = dot y y'.
Proof.
rewrite {1}/euclidean_inner_product chart_sum_split !ffunE chart_unlift_max.
rewrite mulr0 addr0; apply: eq_bigr=> j _.
by rewrite !ffunE chart_unlift_lift.
Qed.

Lemma chart_extend_adjoint (z : W) (y : V) :
  dot z (chart_extend_fun y) = dot (chart_drop_fun z) y.
Proof.
rewrite {1}/euclidean_inner_product chart_sum_split !ffunE chart_unlift_max.
rewrite mulr0 addr0; apply: eq_bigr=> j _.
by rewrite !ffunE chart_unlift_lift.
Qed.

(** Source for [chart_projection_fun]: q(v) = (omission) o H(v),
    supporting Federer 4.2.11, p. 409. *)
Definition chart_projection_fun (v : V) (x : W) : V :=
  chart_drop_fun (H v x).

Lemma chart_projection_linear v : linear (chart_projection_fun v).
Proof.
by move=> a x y; rewrite /chart_projection_fun !linearP.
Qed.

HB.instance Definition _ v := GRing.isLinear.Build R W V *:%R
  (chart_projection_fun v) (chart_projection_linear v).

(** Source for [chart_coprojection_fun]: the adjoint H(v) o
    (y |-> (y,0)), supporting Federer 4.2.11, p. 409. *)
Definition chart_coprojection_fun (v : V) (y : V) : W := H v (chart_extend_fun
  y).

Lemma chart_coprojection_linear v : linear (chart_coprojection_fun v).
Proof.
by move=> a x y; rewrite /chart_coprojection_fun !linearP.
Qed.

HB.instance Definition _ v := GRing.isLinear.Build R V W *:%R
  (chart_coprojection_fun v) (chart_coprojection_linear v).

Lemma chart_projection_orthogonal v :
  is_orthogonal_projection (@euclidean_inner_product R m.+1)
    (@euclidean_inner_product R m)
    (chart_projection_fun v : {linear W -> V}).
Proof.
exists (chart_coprojection_fun v : {linear V -> W}); split.
- move=> x y; rewrite /= /chart_coprojection_fun chart_reflection_isometric.
  exact: chart_extend_dot.
- move=> x y; rewrite /= /chart_coprojection_fun /chart_projection_fun.
  rewrite euclidean_inner_symmetric chart_reflection_symmetric.
  by rewrite [RHS]euclidean_inner_symmetric chart_extend_adjoint.
Qed.

Lemma chart_normal_last v : dot (c v) chart_last = -1.
Proof.
rewrite /euclidean_inner_product chart_sum_split !ffunE chart_unlift_max eqxx.
rewrite mulr1 big1 ?add0r // => j _; rewrite !ffunE.
have -> : (lift ord_max j == ord_max) = false.
  by apply/negbTE; rewrite eq_sym; exact: neq_lift.
by rewrite mulr0.
Qed.

Lemma chart_reflection_last v : H v chart_last = (s v)^-1 *: chart_generator v.
Proof.
have hs := chart_scale_gt0 v.
rewrite /chart_reflection_fun chart_normal_last; apply/ffunP=> i.
rewrite !ffunE; case: (unliftP ord_max i)=> [j ->|->].
- have -> : (lift ord_max j == ord_max) = false.
    by apply/negbTE; rewrite eq_sym; exact: neq_lift.
  rewrite /GRing.scale /=; field; exact: lt0r_neq0.
- rewrite eqxx /GRing.scale /= /chart_scale in hs *; field; exact: lt0r_neq0.
Qed.

Lemma chart_projection_kernel v x :
  chart_projection_fun v x = 0 <-> exists a, x = a *: chart_generator v.
Proof.
have hs := chart_scale_gt0 v; split.
- move=> h0; set a := (H v x) ord_max; exists (a / s v).
  have hx : H v x = a *: chart_last.
    by rewrite [H v x]chart_decompose -/a; rewrite /chart_projection_fun in h0;
      rewrite h0 linear0 add0r.
  rewrite -{1}(chart_reflectionK v x) hx linearZ /=.
  by rewrite chart_reflection_last scalerA.
- move=> [a ->]; rewrite /chart_projection_fun.
  have -> : chart_generator v = s v *: H v chart_last.
    by rewrite chart_reflection_last scalerA mulfV ?lt0r_neq0 // scale1r.
  rewrite !linearZ /= chart_reflectionK.
  have -> : chart_drop_fun chart_last = 0.
    apply/ffunP=> j; rewrite !ffunE.
    have -> : (lift ord_max j == ord_max) = false.
      by apply/negbTE; rewrite eq_sym; exact: neq_lift.
    by [].
  by rewrite !scaler0.
Qed.

Lemma chart_generator_onto (w : W) : w != 0 ->
  exists v a, a != 0 /\ w = a *: chart_generator v.
Proof.
move=> hw.
pose r := Num.sqrt (dot w w).
have hww : 0 < dot w w.
  rewrite lt0r euclidean_inner_nonnegative andbT.
  by rewrite euclidean_inner_eq0.
have hr : 0 < r by rewrite sqrtr_gt0.
have hrr : r ^+ 2 = dot w w by rewrite sqr_sqrtr // ltW.
have hsplit : dot w w = \sum_(j : 'I_m) (w (lift ord_max j)) ^+ 2 + (w
  ord_max) ^+ 2.
  rewrite /euclidean_inner_product chart_sum_split expr2; congr (_ + _).
have hle : (w ord_max) ^+ 2 <= r ^+ 2.
  rewrite hrr hsplit lerDr; apply: sumr_ge0=> j _; exact: sqr_ge0.
have [e [he he2 ht]] : exists e : R, [/\ e != 0, e ^+ 2 = 1 & r - e * w
  ord_max != 0].
  case: (eqVneq (r - w ord_max) 0)=> h.
  - exists (-1); split=> //; first by rewrite oppr_eq0 oner_eq0.
      by rewrite sqrrN expr1n.
    move/eqP: h; rewrite subr_eq0=> /eqP h.
    by rewrite mulN1r opprK -h -mulr2n mulrn_eq0 (gt_eqF hr).
  - by exists 1; split=> //; [exact: oner_neq0|rewrite expr1n|rewrite mul1r].
pose t := r - e * w ord_max.
pose v : V := [ffun j => e * w (lift ord_max j) / t].
have hvv : dot v v = (r + e * w ord_max) / t.
  have hdot : dot v v = (r ^+ 2 - (w ord_max) ^+ 2) / t ^+ 2.
    rewrite /euclidean_inner_product hrr hsplit addrK mulr_suml; apply:
      eq_bigr=> j _.
    rewrite !ffunE; rewrite -[e ^+ 2]/(e ^+ 2) in he2.
    have -> : e * w (lift ord_max j) / t * (e * w (lift ord_max j) / t) =
      e ^+ 2 * (w (lift ord_max j) ^+ 2 / t ^+ 2) by rewrite !expr2; field.
    by rewrite he2 mul1r.
  rewrite hdot.
  have -> : r ^+ 2 - (w ord_max) ^+ 2 = (r - e * w ord_max) * (r + e * w
    ord_max).
    have -> : (w ord_max) ^+ 2 = (e * w ord_max) ^+ 2 by rewrite exprMn he2
      mul1r.
    by rewrite subr_sqr.
  rewrite -/t expr2; field; exact: ht.
exists v, (e * t / 2); split.
  by rewrite !mulf_neq0 // invr_eq0 pnatr_eq0.
apply/ffunP=> i; rewrite !ffunE; case: (unliftP ord_max i)=> [j ->|->].
- rewrite !ffunE /GRing.scale /=.
  have he1 : e * e = 1 by rewrite -expr2.
  transitivity (e * e * w (lift ord_max j)); first by rewrite he1 mul1r.
  field; exact: ht.
- rewrite /GRing.scale /= hvv.
  have he1 : e * e = 1 by rewrite -expr2.
  transitivity (e * e * w ord_max); first by rewrite he1 mul1r.
  move: ht; rewrite /t=> ht; field; exact: ht.
Qed.

Local Notation VT := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation e := (@coordinate_basis R m.+1).

Lemma chart_sum_continuous (T : topologicalType) (N : normedModType R)
    (I : Type) (F : I -> T -> N) (r : seq I) :
  (forall i, continuous (F i)) -> continuous (fun x => \sum_(i <- r) F i x).
Proof.
move=> hF; elim: r=> [|a r ih].
  have -> : (fun x : T => \sum_(i <- [::]) F i x) = (fun=> 0).
    by apply: funext=> x; rewrite big_nil.
  exact: cst_continuous.
have -> : (fun x => \sum_(i <- a :: r) F i x) =
    (F a + (fun x => \sum_(i <- r) F i x)).
  by apply: funext=> x; rewrite big_cons.
move=> x; apply: continuousD; [exact: hF|exact: ih].
Qed.

Lemma chart_scale_continuous : continuous (fun v : VT => (s v : R^o)).
Proof.
have -> : (fun v : VT => (s v : R^o)) =
    (fun=> (1 : R^o)) + (fun v : VT => \sum_(j <- index_enum 'I_m)
      ((v j : R^o) * (v j : R^o))).
  by apply: funext=> v.
move=> v; apply: continuousD; first exact: cst_continuous.
apply: (chart_sum_continuous (F := fun j (w : VT) => (w j : R^o) * (w j :
  R^o))).
move=> j w.
have hc : {for w, continuous (fun u : VT => (u j : R))}.
  exact: (@euclidean_coordinate_continuous R m j w).
exact: (continuousM hc hc).
Qed.

Lemma chart_normal_continuous i : continuous (fun v : VT => (c v i : R)).
Proof.
case hi: (unlift ord_max i)=> [j|].
- have -> : (fun v : VT => (c v i : R)) = (fun v : VT => (v j : R)).
    by apply: funext=> v; rewrite ffunE hi.
  exact: (@euclidean_coordinate_continuous R m j).
- have -> : (fun v : VT => (c v i : R)) = (fun=> -1).
    by apply: funext=> v; rewrite ffunE hi.
  exact: cst_continuous.
Qed.

Lemma chart_projection_column_continuous i :
  continuous (fun v : VT => (chart_projection_fun v (e i) : VT)).
Proof.
apply: euclidean_map_continuous=> j.
have he : (fun v : VT => (chart_projection_fun v (e i) j : R)) =
    (fun=> (e i (lift ord_max j) : R)) - (fun v : VT =>
      (2 * c v i * (s v)^-1 * c v (lift ord_max j))).
  apply: funext=> v; rewrite /chart_projection_fun /chart_reflection_fun.
  rewrite !ffunE (@euclidean_inner_basis R m.+1) liftK.
  have hc : c v (lift ord_max j) = v j by rewrite ffunE liftK.
  by rewrite /GRing.scale /= -hc.
rewrite he=> v; apply: continuousB; first exact: cst_continuous.
apply: continuousM; last exact: chart_normal_continuous.
apply: continuousM; last first.
  apply: continuousV; first by rewrite gt_eqF ?chart_scale_gt0.
  exact: chart_scale_continuous.
apply: continuousM; first exact: cst_continuous.
exact: chart_normal_continuous.
Qed.


Local Notation hBk := (@euclidean_inner_productP R m.+1).
Local Notation hBm := (@euclidean_inner_productP R m).
Local Notation hbk := (@coordinate_basisP R m.+1).
Local Notation HM := ([the metricType R of
  inner_metric_space (hom_inner_productP hBk hBm hbk)]).

(** Source for [chart_projection]: the member q(v) of O*(m+1,m),
    supporting Federer 4.2.11, p. 409. *)
Definition chart_projection (v : V) : orthogonal_projection_metric_space R
  m.+1 m :=
  orthogonal_projection_of hBm hBk hbk (chart_projection_orthogonal v).

Lemma chart_projectionE v x :
  euclidean_projection_linear (chart_projection v) x = chart_projection_fun v x.
Proof. by []. Qed.

Lemma chart_projection_continuous :
  continuous (chart_projection : VT -> orthogonal_projection_metric_space R
    m.+1 m).
Proof.
change (continuous (chart_projection : VT -> euclidean_projection_space R m.+1
  m)).
apply: (@set_type_continuous_into HM (euclidean_orthogonal_projections R m.+1
  m) VT).
have -> : set_val \o (chart_projection : VT -> euclidean_projection_space R
  m.+1 m) =
    (fun v : VT => \sum_(i <- index_enum 'I_m.+1)
      (hom_rank_one hBk (e i) (chart_projection_fun v (e i)) : HM)).
  apply: funext=> v; apply: hom_ext=> x /=.
  rewrite (big_morph (fun f : Hom (R_n R m.+1) (R_n R m) => f x)
    (fun f g => hom_addE f g x) (hom_zeroE (R_n R m) x)).
  have -> : \sum_(i <- index_enum 'I_m.+1)
      (hom_rank_one hBk (e i) (chart_projection_fun v (e i)) : Hom _ _) x =
      \sum_i x i *: chart_projection_fun v (e i).
    by apply: eq_bigr=> i _; rewrite hom_rank_oneE (@euclidean_inner_basis R
      m.+1).
  by rewrite -[in LHS](euclidean_coordinate_expansion x) linear_sum /=;
    under eq_bigr do rewrite linearZ.
apply: chart_sum_continuous=> i v.
have h1 := @chart_projection_column_continuous i v.
have h2 := @hom_rank_one_continuous R _ _ _ _ hBk hBm _ _ hbk (e i)
  (chart_projection_fun v (e i)).
exact: (continuous_comp h1 h2).
Qed.

End ReflectionChart.
