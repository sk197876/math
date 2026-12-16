(** Menne (2010), proof of Lemma 3.15(3) and (5), pp. 394 and 396.
    Lemma 3.11 gives a lower mass bound for the union of displaced
    cones on a full fibre. For (5) the displacement is zero. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm Hom MetricSubsetBackground MetricClosedBalls
  MetricDensities NonnegativeSum NonnegativeSumRestriction NonnegativeSumSupport
  CoveringFamilyUP EuclideanBallVolume MeasureUP MeasureBasic MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement
  AllardLocalVarifolds AllardLocalWeightRegularity AllardLocalFirstVariation.
From Menne2010 Require Import MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Lemma57Statement Approximation315Balls Approximation315Height
  Approximation315Function Approximation315Graph.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FullFibreMass.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n+m)).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation X := (inner_metric_space IP).
Local Notation Y0 := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R (n+m) n).
Local Notation point := (@grassmann_bundle_point R (n+m) n).
Local Notation G := (projection_grassmann R (n+m) n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation Ball := (@metric_closed_ball R X).
Variables (T : G) (pi : Hom E (R_n R n)) (sigma : Hom E (R_n R m)).
Hypothesis projections : menne_3_14_projections T pi sigma.
Variables (a : X) (r : R) (h : \bar R).
Local Notation Tm := (set_val T : Hom E E).
Local Notation C := (menne_cylinder T a r h).
Local Notation U := (menne_ball_union C (2*r)).
Variable V : set (@metric_subset R GB (point @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R (n+m) n U V).
Local Notation tilt := (menne_local_tilt T V).
Variables (epsilon1 : R) (Q : nat).
Local Notation B := (menne_3_15_bad_set mu variation tilt C r epsilon1).
Local Notation A := (C `\` B).
Local Notation Y := (menne_3_15_Y mu pi A Q a r).
Local Notation Xs y := (menne_3_15_positive_fibre mu pi A y).

(** Source for [menne_3_15_full_fibre_cone_mass]: Menne (2010),
    proof of Lemma 3.15(3) and (5), pp. 394 and 396. Apply 3.11
    with a constant horizontal displacement and loss 1/4. *)
Theorem menne_3_15_full_fibre_cone_mass (M s epsilon311 : R) (y : Y0)
    (v : E) (d t : R) :
  0 < r -> 1 <= M -> 0 <= s -> epsilon1 <= epsilon311 ->
  is_local_integral_varifold V -> menne_locally_bounded_variation V ->
  menne_3_11_open_property m n Q M (1/4) s epsilon311 ->
  (mu U <= (M * omega * r ^+ n)%:E)%E ->
  Y y -> 0 < t -> 0 <= d -> N v <= d -> Tm v = v -> d <= M*t -> d+t <= 2*r ->
  (((Q%:R - 1/4) * omega * t ^+ n)%:E <=
    mu (\bigcup_(x in Xs y) menne_cone_part T s x (x+v)%R t))%E.
Proof.
move=> r0 M1 s0 e1e integral_V bounded_V property311 mass_U Yy t0 d0 vd Tv dMt inside.
have measure_mu := allard_local_weight_is_measure integral_V.1.
have sub_A : Xs y `<=` A by move=> x [[Ax _] _].
have sub_U : menne_ball_union (Xs y) (2*r) `<=` U.
  by move=> z [x hx xz]; exists x; [exact: (sub_A x hx).1 |].
have flat x z : Xs y x -> Xs y z -> N (Tm (z-x)) <= s * N (z-x).
  move=> [[_ px] _] [[_ pz] _].
  rewrite (@menne_3_15_fibre_T R n m T pi sigma projections x z);
    last by rewrite px pz.
  now rewrite inner_norm0; exact: mulr_ge0 s0 (inner_norm_nonnegative _ _).
have flat_shift x z : Xs y x -> Xs y z ->
    N (Tm ((z+v)-(x+v))) <= s*N ((z+v)-(x+v)).
  by rewrite opprD addrACA subrr addr0; exact: flat.
have displ x : Xs y x -> N ((x+v)-x) <= d /\ Tm ((x+v)-x) = (x+v)-x.
  by move=> _; rewrite addrC addKr; split.
have sum_lower : nonnegative_sum (Xs y) (lower_metric_density n mu) = (Q%:R)%:E.
  have lo_up x : Xs y x -> lower_metric_density n mu x = upper_metric_density n mu x.
    move=> [in_fibre _]; have [upper density_x] := menne_3_15_Y_theta Yy in_fibre.
    by rewrite upper density_x.2.
  have upper0 x : menne2012_fibre pi A y x -> (0 <= upper_metric_density n mu x)%E.
    by move=> hx; rewrite (menne_3_15_Y_theta Yy hx).1 lee_fin ler0n.
  rewrite (nonnegative_sum_ext lo_up) -Yy.2.1.
  rewrite (nonnegative_sum_split [set x | (0 < upper_metric_density n mu x)%E] upper0).
  rewrite (@nonnegative_sum_zero _ _ (_ `\` _)) ?adde0 // => x [hx /negP].
  by rewrite -leNgt=> le0; apply/eqP; rewrite eq_le le0 upper0.
have count : (((Q%:R - 1 + 1/4)%:E) <= nonnegative_sum (Xs y) (lower_metric_density n mu))%E.
  rewrite sum_lower lee_fin.
  have : (1 / 4 : R) <= 1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
  lra.
have ball_mass x : Xs y x -> measure_support mu x ->
    (mu (metric_open_ball x (2*r)) <= (M * omega * (2*r) ^+ n)%:E)%E.
  move=> hx _.
  have sub : metric_open_ball x (2*r) `<=` U by move=> z hz; exists x=> //; exact: (sub_A x hx).1.
  apply: le_trans (measure_mono measure_mu sub) (le_trans mass_U _).
  rewrite lee_fin; apply: ler_wpM2l.
  - exact: mulr_ge0 (le_trans ler01 M1) (ltW (euclidean_unit_ball_volumeE R n).2).
  - rewrite exprMn; apply: ler_peMl; first by rewrite exprn_ge0 // ltW.
    by apply: exprn_ege1; lra.
have good x rho : Xs y x -> measure_support mu x -> 0 < rho < 2*r ->
    menne_good_ball mu variation tilt epsilon311 x rho.
  move=> [hA posx] _ range.
  have good_e1 := @menne_3_15_A_good_balls R n m C r T V epsilon1 x
    hA.1.1 hA.1.2 posx rho range.
  exact: (menne_good_ball_mono integral_V e1e good_e1).
have r2 : 0 < 2*r by rewrite mulr_gt0.
exact: (property311 U V (Xs y) T d (2*r) t (fun x => x+v) sub_U flat flat_shift displ
  d0 r2 t0 dMt inside integral_V bounded_V count ball_mass good).
Qed.

(** Source for [menne_3_15_full_fibre_ball_mass]: Menne (2010),
    proof of Lemma 3.15(5), p. 396. Take zero displacement in
    the previous estimate and include the cones in the balls. *)
Theorem menne_3_15_full_fibre_ball_mass (M s epsilon311 : R) (y : Y0) (t : R) :
  0 < r -> 1 <= M -> 0 <= s -> epsilon1 <= epsilon311 ->
  is_local_integral_varifold V -> menne_locally_bounded_variation V ->
  menne_3_11_open_property m n Q M (1/4) s epsilon311 ->
  (mu U <= (M * omega * r ^+ n)%:E)%E ->
  Y y -> 0 < t < 2*r ->
  (((Q%:R - 1/4) * omega * t ^+ n)%:E <= mu (\bigcup_(x in Xs y) Ball x t))%E.
Proof.
move=> r0 M1 s0 e1e integral_V bounded_V property311 mass_U Yy /andP [t0 tr].
have Mt : 0 <= M*t := mulr_ge0 (le_trans ler01 M1) (ltW t0).
have t_inside : 0 + t <= 2*r by rewrite add0r; exact: ltW tr.
have bound := @menne_3_15_full_fibre_cone_mass M s epsilon311 y 0 0 t
  r0 M1 s0 e1e integral_V bounded_V property311 mass_U Yy t0 (lexx _)
  (ltac:(by rewrite inner_norm0)) (linear0 Tm) Mt t_inside.
apply: le_trans bound (measure_mono (allard_local_weight_is_measure integral_V.1) _).
move=> z [x in_fibre [xz _]]; exists x=> //.
by move: xz; rewrite addr0 => /ltW.
Qed.

End FullFibreMass.
