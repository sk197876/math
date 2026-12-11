(** Federer (1969), 4.1.14, p. 371, and 4.1.11, p. 366: the map
    1_R x f of the time-space product, used to prove that the
    interval product [0,1] x T commutes with Lipschitz images.
    For f locally Lipschitz on Z, the map 1_R x f is locally Lipschitz
    on A x Z and maps A x Z into A x V (2.2.7, p. 64).  For a smooth
    sequence g_i approximating f near K as in 4.1.14, p. 370, the maps
    1_R x g_i form a smooth sequence approximating 1_R x f near the
    cylinder [0,1] x K. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormRegularity NormFiniteLinearBound
  InnerNorm
  InnerNormInequalities HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanBlockCoordinates
  EuclideanBlockLinear EuclideanBlockLinearMaps EuclideanBlockNorms
  EuclideanCartesianLinear EuclideanCartesianMap EuclideanMetricProduct
  CoareaPerturbationBound
  LipschitzUP NormLocalLipschitzLinearMaps SmoothCompactSet
  SmoothClassOpenRestriction SmoothLipschitzDifferentialRestriction
  CurrentMapDifferential EuclideanHomOperator CurrentSmoothApproximationUP
  CurrentOpenIdentitySmooth CurrentCartesianDomain CurrentCartesianMapClass
  CurrentHomotopyUP CurrentHomotopyDomain CurrentCompactTimeCylinder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TimeProductMap.
Variable R : realType.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R nu).
Local Notation Line := (R_n R 1%N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R nu)).
Local Notation NL := (inner_norm (@euclidean_inner_productP R 1%N)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R (1 + n)%N)).
Local Notation NW := (inner_norm (@euclidean_inner_productP R (1 + nu)%N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY :=
  (inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation hNL :=
  (inner_norm_real_norm (@euclidean_inner_productP R 1%N)).
Local Notation hNZ :=
  (inner_norm_real_norm (@euclidean_inner_productP R (1 + n)%N)).
Local Notation hNW :=
  (inner_norm_real_norm (@euclidean_inner_productP R (1 + nu)%N)).
Local Notation Time f :=
  (@euclidean_cartesian_map R 1%N n 1%N nu (fun t : Line => t) f).
Local Notation last z := (@euclidean_block_split R 1%N n z).2.

(** Source for [time_cartesian_map_difference_bound]:
    |(1 x f)(z) - (1 x g)(w)| <= |z - w| + |f(q z) - g(q w)| for the
    block coordinates of 4.1.8, p. 360, supporting Federer 4.1.14,
    p. 371. *)
Lemma time_cartesian_map_difference_bound (f g : X -> Y) z w :
  NW (Time f z - Time g w) <= NZ (z - w) + NY (f (last z) - g (last w)).
Proof.
pose a := (@euclidean_block_split R 1%N n z).1.
pose b := (@euclidean_block_split R 1%N n w).1.
have hJoin : Time f z - Time g w =
    @euclidean_block_join R 1%N nu (a - b, f (last z) - g (last w)).
  exact: esym (@euclidean_block_join_difference R 1%N nu
    (a, f (last z)) (b, g (last w))).
rewrite hJoin euclidean_block_join_sum.
apply: le_trans (inner_norm_triangle _ _ _) _.
rewrite euclidean_first_injection_norm euclidean_last_injection_norm.
rewrite lerD2r.
have hLinear : a - b = @euclidean_first_block_map R 1%N n (z - w).
  by rewrite (linB (hom_linear (@euclidean_first_block_map R 1%N n))).
rewrite hLinear.
exact: (coarea_block_projection_norms (z - w)).1.
Qed.

(** Source for [time_cartesian_map_lipschitz]: Lip(1 x g) <= 1 + L
    if Lip(g) <= L, 2.2.7, p. 64, supporting the smooth sequence of
    Federer 4.1.14, p. 370, for the product map of p. 371. *)
Lemma time_cartesian_map_lipschitz (g : X -> Y) (L : R) : 0 <= L ->
  (forall x y, NY (g x - g y) <= L * NX (x - y)) ->
  forall z w, NW (Time g z - Time g w) <= (1 + L) * NZ (z - w).
Proof.
move=> hL hg z w.
apply: le_trans (time_cartesian_map_difference_bound g g z w) _.
rewrite mulrDl mul1r lerD2l.
apply: le_trans (hg _ _) _.
have hLinear : last z - last w = @euclidean_last_block_map R 1%N n (z - w).
  by rewrite (linB (hom_linear (@euclidean_last_block_map R 1%N n))).
rewrite hLinear.
have hq := (@coarea_block_projection_norms R 1%N n (z - w)).2.
exact: (@ler_wpM2l R L hL _ _ hq).
Qed.

Variable A : set R.
Hypothesis hA : @is_homotopy_parameter_interval R A.
Local Notation AT := (@current_homotopy_time_domain R A).
Local Notation hAT := (@current_homotopy_time_domain_open R A hA).
Local Notation q := (@euclidean_last_block_map R 1%N n).

(** Source for [current_time_product_map_image]: 1 x f maps A x Z
    into A x V if f maps Z into V, Federer 4.1.14, p. 371. *)
Lemma current_time_product_map_image (Z : set X) (V : set Y) (f : X -> Y) :
  (forall x, Z x -> V (f x)) ->
  forall z, @current_homotopy_product_domain R n A Z z ->
    @current_homotopy_product_domain R nu A V (Time f z).
Proof.
move=> hImage.
exact: (@current_cartesian_map_domain_image R 1%N n 1%N nu AT Z AT V
  (fun t : Line => t) f (fun t ht => ht) hImage).
Qed.

(** Source for [current_time_product_map_local_lipschitz]: 1 x f is
    locally Lipschitz on A x Z if f is locally Lipschitz on Z, 2.2.7,
    p. 64, supporting the Lipschitz image of Federer 4.1.14, p. 371. *)
Lemma current_time_product_map_local_lipschitz (Z : set X) (f : X -> Y) :
  @is_locally_metric_lipschitz R (real_norm_metric_space hNX)
    (real_norm_metric_space hNY) Z f ->
  @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
    (real_norm_metric_space hNW) (@current_homotopy_product_domain R n A Z)
    (Time f).
Proof.
move=> hLocal.
have hLast : norm_bounded_linear NZ NX q.
  exact: (@norm_finite_linear_bounded R (R_n R (1 + n)%N) X NZ NX hNZ hNX
    (1 + n)%N (@coordinate_basis R (1 + n)%N)
    (@coordinate_basisP R (1 + n)%N) q).
have hComposite := @norm_local_lipschitz_linear_precompose R
  (R_n R (1 + n)%N) X Y NZ NX NY hNZ hNX hNY
  (@current_homotopy_product_domain R n A Z) Z q f hLast
  (fun z hz => hz.2) hLocal.
move=> z hz.
have [W [hW [M [hM hBound]]]] := hComposite z hz.
exists W; split; first exact: hW.
have hM1 : 0 < 1 + M by rewrite addr_gt0 ?ltr01.
exists (1 + M); split; first exact: hM1.
split; first exact: ltW hM1.
move=> x y hx hy.
change (is_true (NW (Time f x - Time f y) <= (1 + M) * NZ (x - y))).
have hPiece := hBound.2 x y hx hy.
change (is_true (NY (f (last x) - f (last y)) <= M * NZ (x - y))) in hPiece.
apply: le_trans (time_cartesian_map_difference_bound f f x y) _.
by rewrite mulrDl mul1r lerD2l.
Qed.

Variables (W : set X) (V : set Y).
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation AW := (@current_homotopy_product_domain R n A W).
Local Notation AV := (@current_homotopy_product_domain R nu A V).
Local Notation hAW := (@current_cartesian_domain_open R 1%N n AT W hAT hW).
Variable K : smooth_compact_set hNX W.
Variables (f : X -> Y) (g : nat -> X -> Y) (L : R).
Hypothesis hL : 0 <= L.
Hypothesis hClass : forall i, norm_class_all_orders hNX hNY setT (g i).
Hypothesis hImage : forall i x, W x -> V (g i x).
Hypothesis hLipschitz : forall i x y, NY (g i x - g i y) <= L * NX (x - y).
Hypothesis hUniform : forall eta : R, 0 < eta -> exists N : nat,
  forall i : nat, (N <= i)%N -> forall x, smooth_compact_carrier K x ->
    NY (g i x - f x) < eta.

(** Source for [current_time_product_smooth_approximation]: the maps
    1 x g_i are a smooth sequence approximating 1 x f near
    [0,1] x K in the sense of Federer 4.1.14, p. 370, applied to the
    product map of p. 371. *)
Lemma current_time_product_smooth_approximation :
  @is_current_smooth_approximation R (1 + n)%N (1 + nu)%N AW AV
    (@current_compact_time_cylinder R n A W hA K) (Time f)
    (fun i => Time (g i)).
Proof.
pose hFullTime := fun t (_ : True) => @norm_full_domain_interior R Line NL t.
pose hId := @current_open_identity_smooth R 1%N (fun _ : Line => True)
  hFullTime.
constructor.
- move=> i; exact: current_time_product_map_image (hImage i).
- move=> i; exact: (@current_cartesian_map_on_open_product_smooth R 1%N n
    1%N nu (fun t : Line => t) (g i) hId (hClass i) AT W hAT hW).
- exists (1 + L); split; first by rewrite addr_ge0 ?ler01.
  move=> i z hz.
  apply: (@smooth_global_lipschitz_differential_restriction R (1 + n)%N
    (1 + nu)%N (Time (g i)) (1 + L) AW).
  + by rewrite addr_ge0 ?ler01.
  + exact: (@current_cartesian_map_smooth R 1%N n 1%N nu
      (fun t : Line => t) (g i) hId (hClass i)).
  + exact: time_cartesian_map_lipschitz hL (hLipschitz i).
  + exact: hAW.
  + exact: smooth_compact_in_domain _ _ hz.
- move=> eta hEta.
  have [N hN] := hUniform hEta.
  exists N => i hi z hz.
  apply: le_lt_trans (time_cartesian_map_difference_bound (g i) f z z) _.
  rewrite subrr (real_seminorm_zero hNZ.1) add0r.
  exact: hN i hi _ hz.2.
Qed.
End TimeProductMap.
