(** Federer (1969), 4.2.4, printed p. 401, the coordinate case. With
    0-based indices and mm the index of x_(m+1) (so mm = m in 'I_n):
    V = {x : x_i = 0 for i <= mm}, Y = {x : x_i = 1 for i >= mm},
    c_i = 0 for i <= mm and c_i = 1 for i > mm, alpha(x) = x_mm and
    beta(x) = (x_0, ..., x_mm, 0, ..., 0). Then
    f(x) = c + beta(x-c)/alpha(x-c) = (x_0/x_mm, ..., x_(m-1)/x_mm, 1, ..., 1)
    where x_mm <> 0, Df(x) h has i-th coordinate (h_i - h_mm x_i/x_mm)/x_mm
    for i < m and 0 otherwise, and
    ||Df(x)|| <= (1 + sum_(i<m) |x_i/x_mm|)/|x_mm|.
    The differential is obtained from CentralProjectionDifferential.v. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric
  InnerNorm InnerNormInequalities HilbertFormCompactness NormDifferentialUP
  NormFiniteLinearBound Hom FiniteCoordinates EuclideanCoordinateTopology
  EuclideanCoordinateMetric EuclideanCoordinateStaircase
  SphereIntegralParametric HomSpaceTopology EuclideanHomOperator
  CentralProjectionDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CentralCoordinate.
Variable R : realType.
Variables n m : nat.
Hypothesis hmn : (m < n)%N.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation mm := (Ordinal hmn).

(** Source for [central_coordinate_centre]: the point c with c_i = 0 for
    i = 1, ..., m+1 and c_i = 1 for i = m+2, ..., n, Federer 4.2.4,
    p. 401. *)
Definition central_coordinate_centre : X :=
  [ffun i : 'I_n => if (m < i)%N then 1 else 0].

(** Source for [central_coordinate_centre_plane]: the plane
    V = R^n /\ {x : x_i = 0 for i = 1, ..., m+1}, Federer 4.2.4, p. 401. *)
Definition central_coordinate_centre_plane : set X :=
  [set x | forall i : 'I_n, (i <= m)%N -> x i = 0].

(** Source for [central_coordinate_target_plane]: the plane
    Y = R^n /\ {x : x_i = 1 for i = m+1, ..., n}, Federer 4.2.4, p. 401. *)
Definition central_coordinate_target_plane : set X :=
  [set x | forall i : 'I_n, (m <= i)%N -> x i = 1].

Definition central_coordinate_alpha_fun (x : X) : R^o := x mm.

Lemma central_coordinate_alpha_linear : linear central_coordinate_alpha_fun.
Proof. by move=> a x y; rewrite /central_coordinate_alpha_fun !ffunE. Qed.

HB.instance Definition _ := GRing.isLinear.Build R X R^o *:%R
  central_coordinate_alpha_fun central_coordinate_alpha_linear.

(** Source for [central_coordinate_alpha]: alpha(x) = x_(m+1), Federer
    4.2.4, p. 401. *)
Definition central_coordinate_alpha : {linear X -> R^o} :=
  central_coordinate_alpha_fun.

Definition central_coordinate_beta_fun (x : X) : X :=
  [ffun i : 'I_n => if (i <= m)%N then x i else 0].

Lemma central_coordinate_beta_linear : linear central_coordinate_beta_fun.
Proof.
move=> a x y; apply/ffunP=> i; rewrite /central_coordinate_beta_fun !ffunE.
by case: ifP=> _ //; rewrite ?mulr0 ?scaler0 addr0.
Qed.

HB.instance Definition _ := GRing.isLinear.Build R X X *:%R
  central_coordinate_beta_fun central_coordinate_beta_linear.

(** Source for [central_coordinate_beta]:
    beta(x) = (x_1, ..., x_(m+1), 0, ..., 0), Federer 4.2.4, p. 401. *)
Definition central_coordinate_beta : {linear X -> X} :=
  central_coordinate_beta_fun.

Lemma central_coordinate_alphaE x : central_coordinate_alpha x = x mm.
Proof. by []. Qed.

Lemma central_coordinate_betaE x i :
  central_coordinate_beta x i = if (i <= m)%N then x i else 0.
Proof. exact: ffunE. Qed.

(** Source for [central_coordinate_projection]: the displayed
    f(x) = (x_1/x_(m+1), ..., x_m/x_(m+1), 1, ..., 1), Federer 4.2.4,
    p. 401. *)
Definition central_coordinate_projection (x : X) : X :=
  [ffun i : 'I_n => if (i < m)%N then x i / x mm else 1].

Lemma central_coordinate_centre_mm : central_coordinate_centre mm = 0.
Proof. by rewrite ffunE ltnn. Qed.

Lemma central_coordinate_alpha_shift x :
  central_coordinate_alpha (x - central_coordinate_centre) = x mm.
Proof.
by rewrite central_coordinate_alphaE !ffunE ltnn subr0.
Qed.

(** Source for [central_coordinate_formula]: Federer 4.2.4, p. 401,
    f(x) = c + [alpha(x-c)]^{-1} beta(x-c) equals the displayed
    coordinate formula in case x_(m+1) <> 0. *)
Lemma central_coordinate_formula (x : X) : x mm != 0 ->
  central_projection_map central_coordinate_centre central_coordinate_alpha
    central_coordinate_beta x = central_coordinate_projection x.
Proof.
move=> hx; rewrite /central_projection_map central_coordinate_alpha_shift.
apply/ffunP=> i; rewrite !ffunE.
case: (ltngtP i m)=> him.
- by rewrite add0r subr0 mulrC.
- by rewrite scaler0 addr0.
- have -> : i = mm by apply: val_inj.
  by rewrite subr0 add0r; exact: mulVf.
Qed.

(** Source for [central_coordinate_laws]: Federer 4.2.4, p. 401: c lies
    in V, alpha and beta vanish on tau_(-c)(V), V and Y are disjoint and
    f maps into Y. *)
Lemma central_coordinate_laws :
  central_coordinate_centre_plane central_coordinate_centre /\
  (forall x, central_coordinate_centre_plane x ->
    central_coordinate_alpha (x - central_coordinate_centre) = 0 /\
    central_coordinate_beta (x - central_coordinate_centre) = 0) /\
  (forall x, central_coordinate_centre_plane x ->
    ~ central_coordinate_target_plane x) /\
  (forall x : X, x mm != 0 ->
    central_coordinate_target_plane (central_coordinate_projection x)).
Proof.
split; first by move=> i hi; rewrite ffunE ltnNge hi.
split.
  move=> x hx; rewrite central_coordinate_alpha_shift hx //; split=> //.
  apply/ffunP=> i; rewrite !ffunE; case: ifP=> hi //.
  by rewrite ltnNge hi subr0 hx.
split.
  by move=> x hV hY; have := hY mm (leqnn m); rewrite hV //= => /eqP;
    rewrite eq_sym oner_eq0.
by move=> x hx i hi; rewrite ffunE ltnNge hi.
Qed.

Definition central_coordinate_differential_fun (x h : X) : X :=
  [ffun i : 'I_n => if (i < m)%N then (h i - h mm * x i / x mm) / x mm
    else 0].

Lemma central_coordinate_differential_linear x :
  linear (central_coordinate_differential_fun x).
Proof.
move=> a h k; apply/ffunP=> i; rewrite !ffunE.
case: ifP=> _; rewrite /GRing.scale /=; [ring | by rewrite mulr0 addr0].
Qed.

HB.instance Definition _ x := GRing.isLinear.Build R X X *:%R
  (central_coordinate_differential_fun x)
  (central_coordinate_differential_linear x).

(** Source for [central_coordinate_differential]: Federer 4.2.4, p. 401,
    "D f(x) maps h onto the point whose i-th coordinate equals
    (h_i - h_(m+1) x_i/x_(m+1))/x_(m+1) for i = 1, ..., m and whose other
    coordinates equal 0". *)
Definition central_coordinate_differential (x : X) : Hom X X :=
  hom_of_linear (central_coordinate_differential_fun x).

Lemma central_coordinate_differentialE x h i :
  central_coordinate_differential x h i =
  if (i < m)%N then (h i - h mm * x i / x mm) / x mm else 0.
Proof. by rewrite hom_of_linearE ffunE. Qed.

Lemma central_coordinate_differential_general (x : X) : x mm != 0 ->
  forall h, central_coordinate_differential x h =
    (central_coordinate_alpha (x - central_coordinate_centre))^-1 *:
      central_coordinate_beta h -
    (central_coordinate_alpha h /
      central_coordinate_alpha (x - central_coordinate_centre) ^+ 2) *:
      central_coordinate_beta (x - central_coordinate_centre).
Proof.
move=> hx h; rewrite central_coordinate_alpha_shift central_coordinate_alphaE.
apply/ffunP=> i; rewrite central_coordinate_differentialE !ffunE.
case: (ltngtP i m)=> him.
- by rewrite /GRing.scale /= subr0; field; rewrite ?hx.
- by rewrite /GRing.scale /= !mulr0 subr0.
- have -> : i = mm by apply: val_inj.
  by rewrite /GRing.scale /= subr0; field; rewrite ?hx.
Qed.

(** Source for [central_coordinate_has_differential]: Federer 4.2.4,
    p. 401: f is differentiable on dmn f = {x : x_(m+1) <> 0} with the
    displayed D f(x). *)
Theorem central_coordinate_has_differential (x : X) : x mm != 0 ->
  has_norm_differential N N (fun z : X => z mm != 0)
    central_coordinate_projection x (central_coordinate_differential x).
Proof.
move=> hx.
have hg := @central_projection_differential R n central_coordinate_centre x
  central_coordinate_alpha central_coordinate_beta
  (central_coordinate_differential x).
have hD : forall z : X,
    (central_coordinate_alpha (z - central_coordinate_centre) != 0) =
    (z mm != 0) by move=> z; rewrite central_coordinate_alpha_shift.
have hxa : central_coordinate_alpha (x - central_coordinate_centre) != 0.
  by rewrite hD.
have [hint hbd hrem] := hg hxa (central_coordinate_differential_general hx).
split=> //.
- by case: hint=> r [hr hh]; exists r; split=> // h /hh; rewrite hD.
move=> e he; have [d [hd hdd]] := hrem e he.
exists d; split=> // h hxh hh.
have hA : central_coordinate_alpha (x + h - central_coordinate_centre) != 0.
  by rewrite hD.
have := hdd h hA hh.
by rewrite !central_coordinate_formula.
Qed.

Lemma central_coordinate_norm_sum (w : X) :
  N w <= \sum_i `|w i|.
Proof.
rewrite -{1}(euclidean_coordinate_expansion w).
apply: (big_ind2 (fun (a : X) (b : R) => N a <= b)).
- by rewrite (inner_norm0 (@euclidean_inner_productP R n)).
- move=> a b c d h1 h2.
  apply: (le_trans (inner_norm_triangle (@euclidean_inner_productP R n) _ _)).
  exact: lerD.
- move=> i _.
  by rewrite (inner_normZ (@euclidean_inner_productP R n))
    coordinate_basis_inner_norm mulr1.
Qed.

(** Source for [central_coordinate_operator_bound]: Federer 4.2.4,
    p. 401, last display:
    ||Df(x)|| <= (1 + sum_(i=1..m) |x_i/x_(m+1)|)/|x_(m+1)|. *)
Theorem central_coordinate_operator_bound (x : X) : x mm != 0 ->
  euclidean_operator_norm (central_coordinate_differential x) <=
    (1 + \sum_(i : 'I_n | (i < m)%N) `|x i / x mm|) / `|x mm|.
Proof.
move=> hx.
set S := \sum_(i : 'I_n | (i < m)%N) `|x i / x mm|.
have hS : 0 <= S by apply: sumr_ge0=> i _.
have hxm : 0 < `|x mm| by rewrite normr_gt0.
apply: hom_operator_norm_least.
  by rewrite divr_ge0 // addr_ge0.
move=> h.
pose w : X := [ffun i : 'I_n => if (i < m)%N then x i / x mm else 0].
pose p : X := [ffun i : 'I_n => if (i < m)%N then h i else 0].
have hL : central_coordinate_differential x h =
    (x mm)^-1 *: (p - h mm *: w).
  apply/ffunP=> i; rewrite central_coordinate_differentialE !ffunE.
  rewrite /GRing.scale /=.
  by case: ifP=> _; [ring | rewrite !mulr0 subr0 mulr0].
have hp : N p <= N h.
  apply: euclidean_coordinatewise_norm_bound=> i; rewrite ffunE.
  by case: ifP=> _ //; rewrite normr0.
have hw : N w <= S.
  apply: (le_trans (central_coordinate_norm_sum w)).
  rewrite /S [X in _ <= X]big_mkcond /=; apply: ler_sum=> i _; rewrite ffunE.
  by case: ifP=> _ //; rewrite normr0.
have hhm : `|h mm| <= N h := euclidean_coordinate_norm_bound mm h.
have hNh : 0 <= N h := inner_norm_nonnegative _ h.
rewrite hL (inner_normZ (@euclidean_inner_productP R n)) normfV.
rewrite mulrAC [X in _ <= X]mulrC ler_pM2l ?invr_gt0 //.
apply: (le_trans (inner_norm_triangle (@euclidean_inner_productP R n) _ _)).
rewrite (inner_normN (@euclidean_inner_productP R n))
  (inner_normZ (@euclidean_inner_productP R n)) mulrDl mul1r.
apply: lerD=> //.
rewrite [S * _]mulrC; apply: ler_pM=> //; exact: inner_norm_nonnegative.
Qed.

End CentralCoordinate.
