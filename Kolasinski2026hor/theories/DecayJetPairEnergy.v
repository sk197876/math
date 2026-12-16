(** Kolasiński, Lemma 10.5, equation (diff-L2) and the
    following Poincaré estimate. Compare both solutions with
    the same boundary function and larger comparison solution. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP NormDifferentialUP Hom
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanBallVolume TopologicalBorel CoveringFamilyUP
  MeasureUP MeasureRestriction RestrictedFunctionMeasurability
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpNormLaws TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From GT2001 Require Import PotentialMorreyMollification SobolevGradientLength.
From MK2 Require Import VectorSobolevTrace EnergyTestGradient DecaySolutionPoincare DirichletSobolevCoordinateData.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetPairEnergy.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R k).
Local Notation HP := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm HP).
Local Notation B r := (@metric_open_ball R [the metricType R of T] (0%R:T) r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu r := (measure_restrict Leb (B r)).
Local Notation measure_mu r := (measure_restrict_is_measure measure_Leb (B r)).
Local Notation L r f := (total_scalar_lp (mu r) (2:R)%:E f).
Local Notation N r f := (finite_total_scalar_lp_norm (mu r) (2:R)%:E f).
Local Notation length N f g := (fun x : T => N (f x-g x)).

Local Lemma ball_value r : B r = [set x : T | NX (x-0) < r].
Proof. by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE. Qed.

Local Lemma restrict_l2 r a (f : T -> R) : r <= a -> L a f -> L r f /\ N r f <= N a f.
Proof.
rewrite !ball_value.
exact: (@gt_ball_lp_restriction R m 0 2 r a f (ler1n R 2)).
Qed.

Local Lemma norm_difference_triangle (V : lmodType R) (P : V -> V -> R)
    (hP : is_inner_product P) r (f g : X -> V) :
  L r (fun x => inner_norm hP (f x)) -> L r (fun x => inner_norm hP (g x)) ->
  L r (length (inner_norm hP) f g) ->
  N r (length (inner_norm hP) f g) <=
    N r (fun x => inner_norm hP (f x)) + N r (fun x => inner_norm hP (g x)).
Proof.
move=> lp_f lp_g lp_diff.
have lp_sum := @total_scalar_lp_add R T _ (measure_mu r) (2:R)%:E _ _ lp_f lp_g.
apply: le_trans _ (function_seminorm_triangle (finite_total_scalar_lp_norm_laws (measure_mu r) (2:R)%:E) lp_f lp_g).
apply: (@finite_total_scalar_lp_norm_order R T _ (measure_mu r) (2:R)%:E _ _ lp_diff lp_sum)=> x.
rewrite !ger0_norm ?inner_norm_nonnegative ?addr_ge0 ?inner_norm_nonnegative //.
by rewrite -[inner_norm hP (g x)]inner_normN; exact: inner_norm_triangle.
Qed.

Variables (s t : R) (u v g : X -> Y) (F G W : X -> H).
Hypotheses (interior_s : forall x, B (32*s) x -> norm_domain_interior NX (B (32*s)) x)
  (interior_t : forall x, B (32*t) x -> norm_domain_interior NX (B (32*t)) x).
Local Notation Trace_s := (@mk2_6_16_vector_w1p_zero_trace R m k (B (32*s)) interior_s 2).
Local Notation Trace_t := (@mk2_6_16_vector_w1p_zero_trace R m k (B (32*t)) interior_t 2).

Theorem mk2_10_5_pair_energy_and_poincare (E : R) :
  (0 < m)%N -> 0 < s -> s <= t <= 2*s ->
  Trace_s (fun x => u x-g x) (fun x => F x-G x) ->
  Trace_t (fun x => v x-g x) (fun x => W x-G x) ->
  N (32*s) (length NH F G) <= 3*E -> N (32*t) (length NH W G) <= 3*E ->
  L (32*s) (length NH F W) /\ N (32*s) (length NH F W) <= 6*E /\
  L (32*s) (length NY u v) /\ N (32*s) (length NY u v) <= (32+64)*2*3*s*E.
Proof.
move=> m0 s0 /andP[st t2s] trace_s trace_t energy_s energy_t.
pose a := 32*s.
pose b := 32*t.
have a0 : 0 < a by rewrite /a mulr_gt0 ?ltr0n.
have ab : a <= b by rewrite /a /b ler_pM2l ?ltr0n.
have b0 := lt_le_trans a0 ab.
have b_cap : b <= 64*s.
  have h := @ler_wpM2l R 32 (ler0n R 32) _ _ t2s.
  have e : (32:R)*(2*s)=64*s by ring.
  by rewrite e in h.
have p_s := @mk2_9_12_comparison_vector_poincare R m k a interior_s
  (fun x => u x-g x) (fun x => F x-G x) m0 a0 trace_s.
have p_t := @mk2_9_12_comparison_vector_poincare R m k b interior_t
  (fun x => v x-g x) (fun x => W x-G x) m0 b0 trace_t.
have lp_s := trace_s.1.2.2.2.1.
have lp_t := trace_t.1.2.2.2.1.
have lp_val_s := trace_s.1.2.2.1.
have lp_val_t := trace_t.1.2.2.1.
have [lp_restricted cap] := restrict_l2 ab lp_t.
have [lp_val_restricted cap_val] := restrict_l2 ab lp_val_t.
have nested : measure_restrict (mu b) (B a) = mu a.
  apply: funext=> E'; rewrite /measure_restrict setIA.
  have -> : B b `&` B a = B a.
    apply/seteqP; split=> x; first by move=> [].
    by rewrite !ball_value=> hx; split=> //; exact: lt_le_trans hx ab.
  by [].
have meas_t_small := measurable_function_for_restricted_measure (measure_mu b) (B a) trace_t.1.2.1.
rewrite nested in meas_t_small.
have cancel (V : lmodType R) (x y z : V) : (x-z)-(y-z)=x-y.
  by rewrite opprB addrA subrK.
have lp_diff := @mk2_6_16_hom_difference_l2 R m k (B a)
  (fun x => F x-G x) (fun x => W x-G x) trace_s.1.2.1 meas_t_small lp_s lp_restricted.
have grad_bound := @norm_difference_triangle H _ HP a (fun x => F x-G x) (fun x => W x-G x)
  lp_s lp_restricted lp_diff.
have grad_identity : length NH (fun x => F x-G x) (fun x => W x-G x) = length NH F W.
  by apply: funext=> x; rewrite cancel.
rewrite grad_identity in lp_diff grad_bound.
have combined_gradient := lerD energy_s (le_trans cap energy_t).
have factor : 3*E+3*E=6*E by ring.
rewrite factor in combined_gradient.
split; first exact lp_diff.
split; first exact: le_trans grad_bound combined_gradient.
have measurable_B c : measure_measurable Leb (B c).
  by rewrite ball_value; exact: (@gt_ball_lebesgue_measurable R m 0 c).
have measure_ball c : 0 < c -> mu c setT = (euclidean_unit_ball_volume R m*c^+m)%:E.
  by move=> c0; rewrite /measure_restrict setIT ball_value euclidean_ball_measure.
have mass0 c : 0 < c -> 0 <= euclidean_unit_ball_volume R m*c^+m.
  move=> c0; exact: mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (ltW (exprn_gt0 m c0)).
have [coords_s _] := @mk2_7_6_vector_sobolev_coordinate_data R m k (B a) interior_s (measurable_B a)
  _ (fun x => u x-g x) (fun x => F x-G x) (mass0 a a0) (measure_ball a a0) trace_s.1.
have [coords_t _] := @mk2_7_6_vector_sobolev_coordinate_data R m k (B b) interior_t (measurable_B b)
  _ (fun x => v x-g x) (fun x => W x-G x) (mass0 b b0) (measure_ball b b0) trace_t.1.
have val_diff : L a (length NY (fun x => u x-g x) (fun x => v x-g x)).
  apply: (@gt_sobolev_gradient_length_lp R T k _ (measure_mu a) 2 (ler1n R 2))=> j.
  have fj : (fun x : T => ((u x-g x)-(v x-g x)) j) = (fun x => (u x-g x) j-(v x-g x) j).
    by apply: funext=> x; rewrite !ffunE.
  rewrite fj.
  exact: (@total_scalar_lp_subtract R T _ (measure_mu a) (2:R)%:E _ _ (coords_s j) (restrict_l2 ab (coords_t j)).1).
have val_bound := @norm_difference_triangle Y _ JP a (fun x => u x-g x) (fun x => v x-g x)
  lp_val_s lp_val_restricted val_diff.
have val_identity : length NY (fun x => u x-g x) (fun x => v x-g x) = length NY u v.
  by apply: funext=> x; rewrite cancel.
rewrite val_identity in val_bound val_diff.
split; first exact val_diff.
have twice0 (c : R) : 0 <= c -> 0 <= 2*c by move=> c0; rewrite mulr_ge0 ?ler0n.
have s_val := le_trans p_s (@ler_wpM2l R (2*a) (twice0 a (ltW a0)) _ _ energy_s).
have t_val := le_trans (le_trans cap_val p_t) (@ler_wpM2l R (2*b) (twice0 b (ltW b0)) _ _ energy_t).
have E0 : 0 <= 3*E := le_trans
  (function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (measure_mu a) (2:R)%:E) lp_s) energy_s.
have larger := @ler_wpM2r R (3*E) E0 _ _ (@ler_wpM2l R 2 (ler0n R 2) _ _ b_cap).
apply: le_trans val_bound (le_trans (lerD s_val (le_trans t_val larger)) _).
have e : 2*a*(3*E)+2*(64*s)*(3*E)=(32+64)*2*3*s*E by rewrite /a; ring.
by rewrite e.
Qed.

End DecayJetPairEnergy.
