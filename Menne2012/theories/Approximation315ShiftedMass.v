(** Menne (2010), proof of Lemma 3.15(3), pp. 393–394.
    Translate the full fibre over y by π*(ζ−y). The height bound
    leaves room for its narrow cone inside the original cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  Hom MetricSubsetBackground MetricClosedBalls EuclideanBallVolume MetricDensities
  CoveringFamilyUP MeasureUP MeasureBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement
  AllardLocalVarifolds AllardLocalFirstVariation AllardLocalWeightRegularity.
From Menne2010 Require Import MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Lemma57Statement ProjectionPairGeometry Lemma57Geometry
  Approximation315Height Approximation315Function Approximation315FibreMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShiftedFullFibre.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n+m)).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation X := (inner_metric_space IP).
Local Notation Y0 := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N := (inner_norm IP).
Local Notation Nn := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation GB := (grassmann_bundle R (n+m) n).
Local Notation point := (@grassmann_bundle_point R (n+m) n).
Local Notation GA := (projection_grassmann R (n+m) n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation Ball := (@metric_closed_ball R Y0).
Variables (T : GA) (pi : Hom E (R_n R n)) (sigma : Hom E (R_n R m)).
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
Local Notation A := (C `\` (menne_3_15_bad_set mu variation tilt C r epsilon1)).
Local Notation Y := (menne_3_15_Y mu pi A Q a r).
Local Notation Xs y := (menne_3_15_positive_fibre mu pi A y).
Local Notation p := (fun z : X => (pi z : Y0)).

(** The lower bound on the mass projecting into the balanced ball.
    Membership of y in the closed ball gives the nonstrict bound
    on the displacement required in 3.11. *)
Theorem menne_3_15_shifted_full_fibre_mass (M s kappa delta4 epsilon311 : R)
    (zeta y : Y0) (t : R) :
  0 < t <= r -> 1 <= M -> 0 < s -> 0 <= kappa -> s^+2*(1+kappa^+2) = 1 ->
  2*kappa <= delta4 -> epsilon1 <= epsilon311 ->
  is_local_integral_varifold V -> menne_locally_bounded_variation V ->
  menne_3_11_open_property m n Q M (1/4) s epsilon311 ->
  (mu U <= (M*omega*r^+n)%:E)%E ->
  Y y -> Ball zeta t y -> Ball zeta t `<=` Ball (p a) r ->
  (forall x, Xs y x -> ((Nm (sigma x-sigma a))%:E <= h-(delta4*r)%:E)%E) ->
  (((Q%:R-1/4)*omega*t^+n)%:E <= mu (C `&` (p @^-1` Ball zeta t)))%E.
Proof.
move=> /andP [t0 tr] M1 s0 kappa0 s_kappa two_k e1_311 integral_V bounded_V
  property311 mass_U Yy y_ball ball_base height.
have r0 := lt_le_trans t0 tr.
have [pis pis_law] := menne_projection_adjoint projections.
pose v := pis (zeta-y).
have [p_v T_v N_v] := pis_law (zeta-y).
have v_t : N v <= t by rewrite N_v -inner_metric_distanceE.
have tMt : t <= M*t.
  by move: (ler_wpM2r (ltW t0) M1); rewrite mul1r.
have twice : t+t <= 2*r by lra.
have bound := @menne_3_15_full_fibre_cone_mass R n m T pi sigma projections a r h V
  epsilon1 Q M s epsilon311 y v t t r0 M1 (ltW s0) e1_311 integral_V bounded_V
  property311 mass_U Yy t0 (ltW t0) v_t T_v tMt twice.
apply: le_trans bound (measure_mono (allard_local_weight_is_measure integral_V.1) _).
move=> z [x hx [in_shift cone]].
have [[_ p_x] _] := hx.
have p_center : p (x+v) = zeta by rewrite /p linearD /= p_x p_v (addrC y) subrK.
have projected := (menne_projection_distance projections (x+v) z).1.
rewrite p_center in projected.
have projected_ball : Ball zeta t (p z) := le_trans projected (ltW in_shift).
split; last exact: projected_ball.
apply/(menne_cylinder_projections projections); split.
  have hz : mdist (p a) (p z) <= r := ball_base _ projected_ball.
  by move: hz; rewrite (@menne_projection_distanceE R n m pi sigma a z).1.
have base_bound : Nn (pi (z-x)) <= 2*t.
  rewrite -(@menne_projection_distanceE R n m pi sigma x z).1 p_x.
  apply: le_trans (metric_triangle y zeta (p z)) _.
  have y_close : mdist y zeta <= t by rewrite metric_sym.
  have hh := lerD y_close projected_ball.
  by rewrite mulrC mulr_natr.
have transverse := menne_cone_sigma_bound projections s0 kappa0 s_kappa cone.
have transverse_bound : Nm (sigma (z-x)) <= delta4*r.
  apply: le_trans (ltW transverse) (le_trans (ler_wpM2l kappa0 base_bound) _).
  have d0 := le_trans (mulr_ge0 (ler0n R 2) kappa0) two_k.
  have h1 := ler_wpM2r (ltW t0) two_k.
  have h2 := ler_wpM2l d0 tr.
  rewrite mulrA (mulrC kappa 2); exact: le_trans h1 h2.
have -> : sigma (z-a) = sigma (z-x) + (sigma x-sigma a).
  by rewrite !linearB /= addrA subrK.
apply: le_trans (_ : ((Nm (sigma (z-x)) + Nm (sigma x-sigma a))%:E <= h)%E).
  by rewrite lee_fin; exact: inner_norm_triangle.
have bound_E : ((Nm (sigma (z-x)))%:E <= (delta4*r)%:E)%E by rewrite lee_fin.
have added := leeD bound_E (height x hx).
rewrite -EFinD in added.
apply: le_trans added _.
by rewrite addeC subeK.
Qed.

End ShiftedFullFibre.
