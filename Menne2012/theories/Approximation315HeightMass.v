(** Menne (2010), proof of Lemma 3.15(6), p. 397, and Menne
    (2012), proof of Lemma 5.7(8), p. 34. Observation (ii) uses
    Lemma 3.12(1) on the positive-density centres in a full fibre,
    with radius parameters d = r, t = r and outer radius 2r. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormInequalities Hom MetricSubsetBackground MetricClosedBalls
  MetricDensities PartialFunctionUP NonnegativeSum NonnegativeSumRestriction NonnegativeSumSupport
  CoveringFamilyUP EuclideanBallVolume MeasureUP MeasureBasic MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement
  AllardLocalVarifolds AllardLocalWeightRegularity AllardLocalFirstVariation.
From Menne2010 Require Import MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Lemma57Statement Approximation315Balls Approximation315Height
  Approximation315Function Approximation315Graph ProjectionPairGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightMass.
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

Theorem menne_3_15_height_fibre_mass (M s0 kappa0 delta2 delta4 lambda epsilon312 : R)
    (y : Y0) (tau : R) :
  (0 < Q)%N -> 0 < r -> 1 <= M -> 0 < s0 -> 0 <= kappa0 ->
  s0^+2*(1+kappa0^+2) = 1 -> 2*kappa0 <= delta4 -> epsilon1 <= epsilon312 ->
  is_local_integral_varifold V -> menne_locally_bounded_variation V ->
  menne_3_12_open_property m n Q 1 delta2 0 s0 M lambda epsilon312 ->
  (mu U <= (M*omega*r^+n)%:E)%E ->
  (mu C <= ((Q%:R+1-delta2)*omega*r^+n)%:E)%E ->
  Y y -> 0 < tau <= lambda*r ->
  (forall x, Xs y x ->
    ((inner_norm (@euclidean_inner_productP R m) (sigma x-sigma a))%:E <= h-(delta4*r)%:E)%E) ->
  (mu (\bigcup_(x in Xs y) Ball x tau) <= ((Q%:R+1)*omega*tau^+n)%:E)%E.
Proof.
move=> Q0 r0 M1 s_pos kappa_pos s_kappa two_k e1_312 int_V bounded_V
  property312 mass_U mass_C Yy tau_range height.
have mu_measure := allard_local_weight_is_measure int_V.1.
have sub_A : Xs y `<=` A by move=> x [[Ax _] _].
have C_X x : Xs y x -> C x := fun hx => (sub_A x hx).1.
have pi_X x : Xs y x -> pi x = y by move=> [[_ ->]].
have nat_X x : Xs y x -> exists k : nat,
    (0 < k)%N /\ partial_function_graph (metric_density n mu) x (k%:R)%:E.
  move=> [fx upper_x]; have [hu hg] := menne_3_15_Y_theta Yy fx.
  eexists; split; last exact: hg.
  by move: upper_x; rewrite hu lte_fin ltr0n.
have upper0 x : menne2012_fibre pi A y x -> (0 <= upper_metric_density n mu x)%E.
  by move=> fx; have [hu _] := menne_3_15_Y_theta Yy fx; rewrite hu lee_fin.
have sum_X : nonnegative_sum (Xs y) (upper_metric_density n mu) = (Q%:R)%:E.
  have [_ [sum_y _]] := Yy.
  rewrite -sum_y (nonnegative_sum_split [set x | (0 < upper_metric_density n mu x)%E] upper0).
  rewrite (@nonnegative_sum_zero _ _ (_ `\` _)) ?adde0 // => x [hx /negP].
  by rewrite -leNgt=> le0; apply/eqP; rewrite eq_le le0 upper0.
have [b in_X] : exists b, Xs y b.
  apply: contrapT=> empty.
  have emptyE : Xs y = set0.
    by apply/seteqP; split=> x hx; [exfalso; apply: empty; exists x |].
  have mass0 : (0 < nonnegative_sum (Xs y) (upper_metric_density n mu))%E.
    by rewrite sum_X lte_fin ltr0n.
  by move: mass0; rewrite emptyE nonnegative_sum_empty ltxx.
pose shift := menne_3_15_shift T a.
pose zeta := shift b-b.
have shift_eq x : Xs y x -> x+zeta = shift x.
  move=> hx.
  have same := @menne_3_15_fibre_T R n m T pi sigma projections b x (ltac:(by rewrite !pi_X)).
  have f_eq : Tm x = Tm b.
    by apply/eqP; rewrite -subr_eq0 -linearB; apply/eqP.
  have T_same : Tm (x-a) = Tm (b-a).
    by rewrite !linearB /= f_eq.
  have zetaE : zeta = - Tm (b-a).
    by rewrite /zeta /shift /menne_3_15_shift addrAC subrr add0r.
  by rewrite zetaE /shift /menne_3_15_shift T_same.
have [zeta_r zeta_T] := @menne_3_15_shift_hypotheses R n m T pi sigma a r h projections b (C_X b in_X).
have sub_U : menne_ball_union (Xs y) (2*r) `<=` U.
  by move=> z [x hx hz]; exists x; [exact: C_X x hx |].
have flat x z : Xs y x -> Xs y z -> Tm x = Tm z.
  move=> hx hz.
  have fibre_eq := @menne_3_15_fibre_T R n m T pi sigma projections z x (ltac:(by rewrite !pi_X)).
  by apply/eqP; rewrite -subr_eq0 -linearB; apply/eqP.
have ball_mass x : Xs y x -> (mu (metric_open_ball x (2*r)) <= (M*omega*(2*r)^+n)%:E)%E.
  move=> hx.
  exact: (menne_3_15_ball_mass r0 int_V (C_X x hx) mass_U (le_trans ler01 M1)).
have good x rho : Xs y x -> 0 < rho < 2*r ->
    menne_good_ball mu variation tilt epsilon312 x rho.
  move=> [fx px] hr.
  have good_e1 := @menne_3_15_A_good_balls R n m C r T V epsilon1 x fx.1.1 fx.1.2 px rho hr.
  exact: (menne_good_ball_mono int_V e1_312 good_e1).
have rM : r <= M*r by move: (ler_wpM2r (ltW r0) M1); rewrite mul1r.
have rr : r+r <= 2*r by lra.
have r2 : 0 < 2*r by rewrite mulr_gt0 ?ltr0n.
have inside_cones : (\bigcup_(x in Xs y) menne_cone_part T s0 x (x+zeta) r) `<=` C.
  move=> z [x hx hz].
  rewrite (shift_eq x hx) in hz.
  have [hp hq] := menne_3_15_cone_box projections s_pos kappa_pos s_kappa (C_X x hx) hz.
  apply/(menne_cylinder_projections projections); split; first exact: hp.
  set Nm := inner_norm (@euclidean_inner_productP R m).
  have q_bound : Nm (sigma z-sigma x) <= delta4*r :=
    le_trans hq (ler_wpM2r (ltW r0) two_k).
  have -> : sigma (z-a) = (sigma z-sigma x)+(sigma x-sigma a).
    by rewrite linearB addrA subrK.
  apply: le_trans (_ : ((Nm (sigma z-sigma x)+Nm (sigma x-sigma a))%:E <= h)%E).
    by rewrite lee_fin; exact: inner_norm_triangle.
  have qbE : ((Nm (sigma z-sigma x))%:E <= (delta4*r)%:E)%E by rewrite lee_fin.
  have add := leeD qbE (height x hx).
  rewrite -EFinD in add.
  apply: le_trans add _.
  by rewrite addeC subeK.
have cone_mass := le_trans (measure_mono mu_measure inside_cones) mass_C.
have bound := (property312 U V (Xs y) T r (2*r) r zeta sub_U (ex_intro _ b in_X) flat
  zeta_r zeta_T (ltW r0) r2 r0 rM rr int_V bounded_V nat_X sum_X ball_mass good cone_mass).1.
exact: bound _ tau_range.
Qed.

End HeightMass.
