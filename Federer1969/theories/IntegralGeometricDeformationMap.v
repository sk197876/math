(** Federer (1969), 4.2.13, p. 410: the weight v and the deformation map
    of the proof of Lemma 4.2.13, transported by a similarity.  Federer
    reduces to eps = 1 by mu_eps, rotates T by t in O(n), and uses the
    weight v = (u_m o tau_a)/n and the map sigma_m o tau_a.  Here the
    similarity phi(x) = eps^-1 g(x), g orthogonal, is put into the maps
    instead of pushing T forward:
      v(x) = u_m(a + phi(x))/n,   f(x) = phi^-1(sigma_m(a + phi(x))),
    where u_m, sigma_m are the functions of 4.2.6, p. 403.  Proved here:
    v is an admissible weight of 4.2.2, p. 397, with v <= 1; f is v
    admissible ("sigma_m o tau_a ... are v admissible", p. 410), by the
    estimate ||D sigma_m(y)|| <= (1 + m)/u_m(y) <= n/u_m(y) of 4.2.6,
    p. 404, the chain rule, and the invariance of L^n null sets under
    Lipschitzian maps; |f(x) - x| <= 2 n^(1/2) eps for a in
    A = [-1, 1]^n ("|sigma_m[tau_a(x)] - x| <= 2n", p. 410, for
    eps = 1); and the points f(x) with |x| <= rho and v(x) > 0 lie in a
    finite union of m dimensional affine subspaces, because
    sigma_m(a + phi(x)) lies in W'_m (4.2.6) and in a compact set, which
    meets only finitely many cubes Clos W'(z), z in Z^n_m (4.2.5,
    p. 402).  This is the hypothesis on the planes in the first
    proposition of 4.2.3, p. 399, used on p. 410. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm InnerNormInequalities HilbertFormCompactness
  InnerMetric GrassmannAbbreviations EuclideanInnerProduct HomSpaceTopology
  EuclideanHomOperator LipschitzUP LipschitzBasic
  MetricLocalLipschitzComposition MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic EuclideanLebesgueDimensions EuclideanLipschitzNullImages
  CurrentCompactMajorantApproximationUP EuclideanCoordinateMetric
  EuclideanCubeRadius EuclideanNormClosedBalls AffineMaps
  AffineSubspaceSpace FlatBoxRigidityAffine CubicalSkeleton CubicalRetraction
  CubicalRetractionLipschitz CubicalRetractionDifferential
  CubicalRetractionSymmetry CubicalSkeletonCurrentCover
  CubicalSkeletonCurrentChart ProductInnerDifferential FiniteCoordinates
  AdmissibleDeformationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [integral_geometric_displacement_split]: supporting
    identity for Federer 4.2.13, p. 410 (the estimate of
    |sigma_m[tau_a(x)] - x|): with y = a + p one has
    p - s = -(s - y) - a. *)
Lemma integral_geometric_displacement_split (V : zmodType) (a p s : V) :
  p - s = - (s - (a + p)) - a.
Proof. by rewrite opprB [a + p]addrC addrAC addrK. Qed.

(** Source for [integral_geometric_affine_remainder]: supporting
    identity for Federer 4.2.13, p. 410: the affine map
    [x |-> a + phi(x)] has vanishing first order remainder,
    a + (p + q) - (a + p) - q = 0. *)
Lemma integral_geometric_affine_remainder (V : zmodType) (a p q : V) :
  a + (p + q) - (a + p) - q = 0.
Proof. by rewrite [a + (p + q)]addrC addrKA [p + q]addrC addrK subrr. Qed.

Section IntegralGeometricDeformationMap.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation En := (inner_metric_space hB).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n).
Variables g gi : Hom X X.
Hypothesis hg : forall x, NX (g x) = NX x.
Hypothesis hgi : forall x, NX (gi x) = NX x.
Hypothesis hgK : cancel g gi.
Hypothesis hgiK : cancel gi g.
Variable eps : R.
Hypothesis heps : 0 < eps.
Variable a : X.
Variable m : nat.
Hypothesis hmn : (m < n)%N.

(** Source for [integral_geometric_chart]: the linear part
    x |-> eps^-1 t(x) of the similarity mu_(1/eps) o t (t = g orthogonal)
    by which Federer reduces 4.2.13 to eps = 1 and rotates T, p. 410
    ("reduced by means of the map mu_eps", "t in O(n)").  Definition. *)
Definition integral_geometric_chart : Hom X X := eps^-1 *: g.

(** Source for [integral_geometric_unchart]: the inverse
    y |-> eps t^-1(y) of [integral_geometric_chart], Federer 4.2.13,
    p. 410 (the maps t#^-1 and mu_eps).  Definition. *)
Definition integral_geometric_unchart : Hom X X := eps *: gi.

Local Notation Phi := integral_geometric_chart.
Local Notation Psi := integral_geometric_unchart.

(** Source for [integral_geometric_weight]: the weight
    v = (u_m o tau_a)/n of Federer 4.2.13, p. 410, transported by the
    similarity: v(x) = u_m(a + phi(x))/n.  Definition. *)
Definition integral_geometric_weight (x : X) : R := u m (a + Phi x) / n%:R.

(** Source for [integral_geometric_retraction]: the map sigma_m o tau_a
    of Federer 4.2.13, p. 410, transported by the similarity:
    f(x) = phi^-1(sigma_m(a + phi(x))).  Definition. *)
Definition integral_geometric_retraction (x : X) : X :=
  Psi (sigma m (a + Phi x)).

Local Notation v := integral_geometric_weight.
Local Notation F := integral_geometric_retraction.

(** Source for [integral_geometric_hom_scale]: supporting lemma for
    Federer 4.2.13, p. 410: a linear map commutes with scalar
    multiplication. *)
Lemma integral_geometric_hom_scale (L : Hom X X) c x : L (c *: x) = c *: L x.
Proof. by rewrite -[L (c *: x)]hom_as_linearE linearZ hom_as_linearE. Qed.

(** Source for [integral_geometric_hom_add]: supporting lemma for
    Federer 4.2.13, p. 410: a linear map commutes with addition. *)
Lemma integral_geometric_hom_add (L : Hom X X) x y : L (x + y) = L x + L y.
Proof. by rewrite -[L (x + y)]hom_as_linearE linearD !hom_as_linearE. Qed.

(** Source for [integral_geometric_hom_sub]: supporting lemma for
    Federer 4.2.13, p. 410: a linear map commutes with subtraction. *)
Lemma integral_geometric_hom_sub (L : Hom X X) x y : L (x - y) = L x - L y.
Proof. by rewrite -[L (x - y)]hom_as_linearE linearB !hom_as_linearE. Qed.

(** Source for [integral_geometric_eps_inv_gt0]: 0 < 1/eps for the
    positive number eps of Federer 4.2.13, p. 410.  Supporting lemma. *)
Lemma integral_geometric_eps_inv_gt0 : 0 < eps^-1.
Proof. by rewrite invr_gt0. Qed.

(** Source for [integral_geometric_eps_inv_ge0]: 0 <= 1/eps for the
    positive number eps of Federer 4.2.13, p. 410.  Supporting lemma. *)
Lemma integral_geometric_eps_inv_ge0 : 0 <= eps^-1.
Proof. exact: (ltW integral_geometric_eps_inv_gt0). Qed.

(** Source for [integral_geometric_chartE]: the value of the chart,
    supporting Federer 4.2.13, p. 410. *)
Lemma integral_geometric_chartE x : Phi x = eps^-1 *: g x.
Proof. exact: hom_scaleE. Qed.

(** Source for [integral_geometric_unchartE]: the value of the inverse
    chart, supporting Federer 4.2.13, p. 410. *)
Lemma integral_geometric_unchartE y : Psi y = eps *: gi y.
Proof. exact: hom_scaleE. Qed.

(** Source for [integral_geometric_chartK]: phi^-1(phi(x)) = x,
    supporting Federer 4.2.13, p. 410 (t#^-1 o t# and mu_eps o
    mu_(1/eps) are identities). *)
Lemma integral_geometric_chartK x : Psi (Phi x) = x.
Proof.
rewrite integral_geometric_unchartE integral_geometric_chartE.
rewrite integral_geometric_hom_scale hgK scalerA mulfV ?scale1r //.
exact: lt0r_neq0.
Qed.

(** Source for [integral_geometric_unchartK]: phi(phi^-1(y)) = y,
    supporting Federer 4.2.13, p. 410. *)
Lemma integral_geometric_unchartK y : Phi (Psi y) = y.
Proof.
rewrite integral_geometric_chartE integral_geometric_unchartE.
rewrite integral_geometric_hom_scale hgiK scalerA mulVf ?scale1r //.
exact: lt0r_neq0.
Qed.

(** Source for [integral_geometric_chart_norm]: |phi(x)| = |x|/eps,
    supporting Federer 4.2.13, p. 410. *)
Lemma integral_geometric_chart_norm x : NX (Phi x) = eps^-1 * NX x.
Proof.
rewrite integral_geometric_chartE inner_normZ hg ger0_norm //.
exact: integral_geometric_eps_inv_ge0.
Qed.

(** Source for [integral_geometric_unchart_norm]: |phi^-1(y)| = eps |y|,
    supporting Federer 4.2.13, p. 410. *)
Lemma integral_geometric_unchart_norm y : NX (Psi y) = eps * NX y.
Proof.
rewrite integral_geometric_unchartE inner_normZ hgi ger0_norm //.
exact: ltW.
Qed.

(** Source for [integral_geometric_n_gt0]: 0 < n, because 0 <= m < n,
    the hypothesis of Federer 4.2.13, p. 410.  Supporting lemma. *)
Lemma integral_geometric_n_gt0 : (0 < n)%N.
Proof. exact: leq_ltn_trans (leq0n m) hmn. Qed.

(** Source for [integral_geometric_weight_ge0]: v >= 0, because
    0 <= u_m <= 1 (4.2.6, p. 403); supporting Federer 4.2.13, p. 410. *)
Lemma integral_geometric_weight_ge0 x : 0 <= v x.
Proof.
rewrite /integral_geometric_weight divr_ge0 ?ler0n //.
by case/andP: (federer_4_2_6_weight_bounds m (a + Phi x)).
Qed.

(** Source for [integral_geometric_weight_le1]: v <= 1/n <= 1, because
    u_m <= 1 (4.2.6, p. 403); supporting Federer 4.2.13, p. 410 (the
    identity sigma_n is v admissible). *)
Lemma integral_geometric_weight_le1 x : v x <= 1.
Proof.
have hn : (0 : R) < n%:R by rewrite ltr0n integral_geometric_n_gt0.
have /andP [h0 h1] := federer_4_2_6_weight_bounds m (a + Phi x).
rewrite /integral_geometric_weight ler_pdivrMr // mul1r.
apply: le_trans h1 _.
by rewrite ler1n integral_geometric_n_gt0.
Qed.

(** Source for [integral_geometric_weight_pos]: v(x) > 0 if and only if
    u_m(a + phi(x)) > 0, i.e. a + phi(x) lies in dmn sigma_m (4.2.6,
    p. 403); supporting Federer 4.2.13, p. 410. *)
Lemma integral_geometric_weight_pos x : (0 < v x) = (0 < u m (a + Phi x)).
Proof.
have hn : (0 : R) < n%:R by rewrite ltr0n integral_geometric_n_gt0.
by rewrite /integral_geometric_weight pmulr_lgt0 // invr_gt0.
Qed.

(** Source for [integral_geometric_weight_admissible]: v is nonnegative
    and Lipschitzian with Lip(v) <= 1/(n eps), since Lip(u_m) <= 1
    (4.2.6, p. 403): an admissible weight of 4.2.2, p. 397, as used in
    Federer 4.2.13, p. 410. *)
Lemma integral_geometric_weight_admissible : is_admissible_weight v.
Proof.
have hn : (0 : R) < n%:R by rewrite ltr0n integral_geometric_n_gt0.
have hc : 0 < eps^-1 / n%:R by apply: divr_gt0=> //;
  exact: integral_geometric_eps_inv_gt0.
split; first exact: integral_geometric_weight_ge0.
exists (eps^-1 / n%:R); split=> //; split; first exact: ltW.
move=> x y _ _.
rewrite real_line_metric_distanceE real_norm_metric_distanceE.
rewrite /integral_geometric_weight -mulrBl normrM.
rewrite [`|_^-1|]ger0_norm; last by rewrite invr_ge0 ler0n.
have hL := federer_4_2_6_weight_lipschitz m (a + Phi x) (a + Phi y).
have e : a + Phi x - (a + Phi y) = Phi (x - y).
  by rewrite integral_geometric_hom_sub opprD addrACA subrr add0r.
rewrite e integral_geometric_chart_norm in hL.
rewrite [_ / _ * _]mulrAC; apply: ler_wpM2r=> //.
by rewrite invr_ge0 ler0n.
Qed.

(** Source for [integral_geometric_chart_lipschitz]: the affine map
    x |-> a + phi(x) is Lipschitzian with constant 1/eps; supporting
    Federer 4.2.13, p. 410. *)
Lemma integral_geometric_chart_lipschitz (A : set X) :
  @is_metric_lipschitz R XT XT A (fun x => a + Phi x).
Proof.
exists eps^-1; split; first exact: integral_geometric_eps_inv_gt0.
split; first exact: integral_geometric_eps_inv_ge0.
move=> x y _ _; rewrite !real_norm_metric_distanceE.
rewrite opprD addrACA subrr add0r -integral_geometric_hom_sub.
by rewrite integral_geometric_chart_norm.
Qed.

(** Source for [integral_geometric_unchart_lipschitz]: phi^-1 is
    Lipschitzian with constant eps; supporting Federer 4.2.13, p. 410. *)
Lemma integral_geometric_unchart_lipschitz (A : set X) :
  @is_metric_lipschitz R XT XT A (fun y => Psi y).
Proof.
exists eps; split=> //; split; first exact: ltW.
move=> x y _ _; rewrite !real_norm_metric_distanceE.
by rewrite -integral_geometric_hom_sub integral_geometric_unchart_norm.
Qed.

(** Source for [integral_geometric_inverse_lipschitz]: the inverse
    y |-> phi^-1(y - a) of x |-> a + phi(x) is Lipschitzian for the
    inner metric of R^n; supporting the transport of L^n null sets in
    Federer 4.2.13, p. 410. *)
Lemma integral_geometric_inverse_lipschitz :
  @is_metric_lipschitz R En En setT (fun y : En => (Psi (y - a) : En)).
Proof.
exists eps; split=> //; split; first exact: ltW.
move=> x y _ _; rewrite !inner_metric_distanceE.
rewrite -integral_geometric_hom_sub integral_geometric_unchart_norm.
by rewrite opprD addrACA subrr addr0.
Qed.

(** Source for [integral_geometric_almost_transport]: if a property holds
    for L^n almost all y, then it holds at a + phi(x) for L^n almost all
    x, because x |-> a + phi(x) has a Lipschitzian inverse and Lipschitz
    maps carry L^n null sets onto null sets (2.10.11, p. 176, with
    2.10.35, p. 197); supporting Federer 4.2.13, p. 410. *)
Lemma integral_geometric_almost_transport (P : set X) :
  measure_almost_everywhere Leb P ->
  measure_almost_everywhere Leb [set x | P (a + Phi x)].
Proof.
rewrite /measure_almost_everywhere=> hP.
have e : ~` [set x | P (a + Phi x)] =
    (fun y : En => (Psi (y - a) : En)) @` (~` P).
  apply/seteqP; split=> [x hx|_ [y hy <-]].
    exists (a + Phi x)=> //.
    by rewrite [a + _]addrC addrK integral_geometric_chartK.
  change (~ P (a + Phi (Psi (y - a)))).
  by rewrite integral_geometric_unchartK addrC subrK.
rewrite e.
exact: (euclidean_lipschitz_selfmap_null_image
  integral_geometric_inverse_lipschitz hP).
Qed.

(** Source for [integral_geometric_chart_differential]: the affine map
    x |-> a + phi(x) has differential phi at every interior point of its
    domain (3.1.1, p. 209); supporting Federer 4.2.13, p. 410. *)
Lemma integral_geometric_chart_differential (A : set X) x :
  norm_domain_interior NX A x ->
  has_norm_differential NX NX A (fun y => a + Phi y) x Phi.
Proof.
move=> hx; constructor=> //.
- exists eps^-1; split; first exact: integral_geometric_eps_inv_ge0.
  by move=> h; rewrite integral_geometric_chart_norm.
- move=> e he; exists 1; split=> // h _ _.
  change (NX (a + Phi (x + h) - (a + Phi x) - Phi h) <= e * NX h).
  rewrite integral_geometric_hom_add integral_geometric_affine_remainder.
  rewrite (inner_norm0 (@euclidean_inner_productP R n)).
  by apply: mulr_ge0; [exact: ltW|exact: inner_norm_nonnegative].
Qed.

(** Source for [integral_geometric_conjugate_operator_norm]: for every
    linear L, ||phi^-1 o L o phi|| <= ||L||, since phi^-1 o L o phi
    multiplies norms by eps ||L|| / eps at most; supporting Federer
    4.2.13, p. 410. *)
Lemma integral_geometric_conjugate_operator_norm (L : Hom X X) :
  euclidean_operator_norm (hom_comp Psi (hom_comp L Phi)) <=
    euclidean_operator_norm L.
Proof.
rewrite /euclidean_operator_norm.
apply: hom_operator_norm_least; first exact: hom_operator_norm_nonnegative.
move=> h; rewrite !hom_compE integral_geometric_unchart_norm.
have hb := hom_operator_norm_bound (@euclidean_inner_productP R n)
  (@euclidean_inner_productP R n) (@coordinate_basisP R n) L (Phi h).
rewrite integral_geometric_chart_norm in hb.
apply: le_trans (ler_wpM2l (ltW heps) hb) _.
by rewrite mulrCA [eps * _]mulrA mulfV ?mul1r // lt0r_neq0.
Qed.

(** Source for [integral_geometric_retraction_admissible]: the map
    f = phi^-1 o sigma_m o tau_a o phi is v admissible ("sigma_m o tau_a
    ... are v = (u_m o tau_a)/n admissible", Federer 4.2.13, p. 410):
    it is locally Lipschitzian on {v > 0} (4.2.6, p. 403), maps bounded
    sets onto bounded sets because |sigma_m(y) - y| <= n^(1/2), and
    ||Df(x)|| <= ||D sigma_m(a + phi(x))|| <= (1 + m)/u_m(a + phi(x))
    <= n/u_m(a + phi(x)) = 1/v(x) for L^n almost all x (4.2.6, p. 404;
    definition of 4.2.2, p. 397). *)
Lemma integral_geometric_retraction_admissible :
  @is_admissible_function R n n v F.
Proof.
have hn : (0 : R) < n%:R by rewrite ltr0n integral_geometric_n_gt0.
have hW x : admissible_domain v x -> 0 < u m (a + Phi x).
  by rewrite /admissible_domain /= integral_geometric_weight_pos.
split.
- apply: (@metric_local_lipschitz_composition R XT XT XT _ setT
    (fun x => sigma m (a + Phi x)) (fun y => Psi y) (fun _ _ => I)).
    apply: (@metric_local_lipschitz_composition R XT XT XT _
      [set y | 0 < u m y] (fun x => a + Phi x) (sigma m) hW).
      exact: metric_lipschitz_is_local (integral_geometric_chart_lipschitz _).
    exact: federer_4_2_6_retraction_locally_lipschitz.
  exact: metric_lipschitz_is_local (integral_geometric_unchart_lipschitz _).
- move=> c; exists (eps * (Num.sqrt n%:R + (NX a + eps^-1 * c))).
  move=> x hx hxc.
  rewrite /integral_geometric_retraction integral_geometric_unchart_norm.
  apply: ler_wpM2l; first exact: ltW.
  have hd := federer_4_2_6_retraction_displacement (hW x hx).
  have := inner_norm_triangle (@euclidean_inner_productP R n)
    (sigma m (a + Phi x) - (a + Phi x)) (a + Phi x).
  rewrite subrK=> htri; apply: le_trans htri _.
  apply: lerD=> //.
  apply: le_trans (inner_norm_triangle (@euclidean_inner_productP R n) a _) _.
  rewrite lerD2l integral_geometric_chart_norm.
  by apply: ler_wpM2l=> //; exact: integral_geometric_eps_inv_ge0.
- have hD := integral_geometric_almost_transport
    (@federer_4_2_6_retraction_differential R n m (ltnW hmn)).
  apply: (@measure_almost_everywhere_mono R _ _
    (euclidean_lebesgue_is_measure R n) _ _ _ hD)=> x [L [hL hb]] hx.
  exists (hom_comp Psi (hom_comp L Phi)); split.
    apply: (@norm_differential_postcompose_linear R X X X NX NX NX
      hNX hNX hNX).
      exists eps; split; first exact: ltW.
      by move=> h; rewrite integral_geometric_unchart_norm.
    apply: (@norm_differential_compose_on R X X X NX NX NX hNX hNX hNX
      (admissible_domain v) [set y | 0 < u m y] (fun y => a + Phi y)
      (sigma m) x Phi L hW _ hL).
    apply: integral_geometric_chart_differential.
    exact: (admissible_domain_interior integral_geometric_weight_admissible hx).
  apply: le_trans (integral_geometric_conjugate_operator_norm L) _.
  apply: le_trans hb _.
  rewrite /= /integral_geometric_weight invf_div; apply: ler_wpM2r.
    rewrite invr_ge0.
    by case/andP: (federer_4_2_6_weight_bounds m (a + Phi x)).
  by rewrite nat1r ler_nat.
Qed.

(** Source for [integral_geometric_retraction_displacement]: Federer
    4.2.13, p. 410: "Since |sigma_m[tau_a(x)] - x| <= 2n for
    x in dmn sigma_m"; here |f(x) - x| <= 2 n^(1/2) eps for v(x) > 0
    and a in A = [-1, 1]^n, from |sigma_m(y) - y| <= n^(1/2) (4.2.6,
    p. 403) and |a| <= n^(1/2).  Federer's bound 2n is weaker. *)
Lemma integral_geometric_retraction_displacement x :
  0 < v x -> @cubical_unit_cube R n a ->
  NX (x - F x) <= 2 * Num.sqrt n%:R * eps.
Proof.
rewrite integral_geometric_weight_pos=> hu ha.
have e : x - F x = Psi (Phi x - sigma m (a + Phi x)).
  by rewrite integral_geometric_hom_sub integral_geometric_chartK.
rewrite e integral_geometric_unchart_norm mulrC; apply: ler_wpM2r.
  exact: ltW.
rewrite (integral_geometric_displacement_split a).
apply: le_trans (inner_norm_triangle (@euclidean_inner_productP R n) _ _) _.
rewrite !(inner_normN (@euclidean_inner_productP R n)) mulr2n mulrDl mul1r.
apply: lerD; first exact: federer_4_2_6_retraction_displacement.
rewrite -[w in _ <= w]mulr1.
apply: euclidean_coordinate_cube_norm_bound=> [|i]; first exact: ler01.
exact: (ha i).
Qed.

(** Source for [integral_geometric_closed_ball_compact]: the closed ball
    {y : |y - b| <= r} of R^n is compact (2.10.43, p. 201, for the norm
    presentation of 4.1.2, p. 347); supporting Federer 4.2.13, p. 410
    (the compact subset of W'_m). *)
Lemma integral_geometric_closed_ball_compact (b : X) (r : R) :
  @compact XT [set y : XT | NX (y - b) <= r].
Proof.
by have := @euclidean_norm_closed_ball_compact R n b r;
  rewrite euclidean_norm_closed_ballE.
Qed.

(** Source for [integral_geometric_retraction_planes]: Federer 4.2.13,
    p. 410: the support of X lies in sigma_m(tau_a[...]), "which is a
    compact subset of W'_m"; a compact subset of W'_m meets only finitely
    many cubes Clos W'(z), z in Z^n_m (4.2.5, p. 402), each contained in
    the m dimensional affine subspace L_z(R^m).  Hence the points f(x)
    with |x| <= rho and v(x) > 0 lie in the union of finitely many m
    dimensional affine subspaces phi^-1(L_z(R^m)), as the first
    proposition of 4.2.3, p. 399, requires.  Supporting lemma. *)
Lemma integral_geometric_retraction_planes (rho : R) :
  exists q (P : 'I_q -> set X),
    (forall j, @is_affine_subspace_dim R X m (P j)) /\
    forall x, NX x <= rho -> 0 < v x -> exists j, P j (F x).
Proof.
pose r := NX a + eps^-1 * rho + Num.sqrt n%:R.
have [q [e [_ [he hcov]]]] := cubical_closed_cells_enumeration m
  (@integral_geometric_closed_ball_compact 0 r).
pose L j (y : R_n R m) : X := Psi (cubical_cube_chart (e j) y).
exists q, (fun j => L j @` setT); split.
  move=> j; apply: (@flat_box_affine_range_plane R m n (L j)).
    move=> y w c d hcd.
    rewrite /L (cubical_cube_chart_affine (e j) y w hcd).
    by rewrite integral_geometric_hom_add !integral_geometric_hom_scale.
  move=> y w hyw; apply: (cubical_cube_chart_injective (he j)).
  have := congr1 (fun z => Phi z) hyw.
  by rewrite /L !integral_geometric_unchartK.
move=> x hx hv.
have hu : 0 < u m (a + Phi x) by rewrite -integral_geometric_weight_pos.
have hsk := federer_4_2_6_retraction_skeleton (ltnW hmn) hu.
have [z hz hzc] := cubical_skeleton_closed_cells (ltnW hmn) hsk.
have hK : NX (sigma m (a + Phi x) - 0) <= r.
  rewrite subr0.
  have := inner_norm_triangle (@euclidean_inner_productP R n)
    (sigma m (a + Phi x) - (a + Phi x)) (a + Phi x).
  rewrite subrK=> htri; apply: le_trans htri _.
  rewrite /r addrC; apply: lerD; last first.
    exact: federer_4_2_6_retraction_displacement.
  apply: le_trans (inner_norm_triangle (@euclidean_inner_productP R n) a _) _.
  rewrite lerD2l integral_geometric_chart_norm.
  by apply: ler_wpM2l=> //; exact: integral_geometric_eps_inv_ge0.
have [j hj] := hcov z hz (ex_intro _ (sigma m (a + Phi x)) (conj hK hzc)).
exists j.
move: hzc; rewrite -hj -(cubical_cube_chart_closed_image (he j)).
move=> [y _ hy]; exists y=> //.
by rewrite /L hy.
Qed.
End IntegralGeometricDeformationMap.
