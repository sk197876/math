(** OpenAI (2026), Lemma 7.1. The overlap estimate on consecutive radii *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MetricClosedBalls GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric RealNormUP HilbertFormCompactness.
From Federer Require Import TensorUP Hom Bilinear CoveringFamilyUP
  MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
From Federer Require Import ComplexScalarUP ComplexScalarSealed RealTrigonometryUP
  CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import DescentScale FitFamily GluedJet FitOrders FitSetup
  FitLocalImprovement FitProjectedPair FitHeightStep FitThreshold FitConstants FitStoredPatch
  FitStepSize FitCellDomains FitPairSystem FitPairAllowance FitPairMeasured FitStoredBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStoredOverlap.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (a : X n) (U : set (X n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).
Variables (Q j J : nat).
Variable frame : mk2_8_2_projections T p q.
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation ob := (@metric_open_ball R (X m)).
Local Notation orders := (@aer_fit_gain_order m j).
Variable Z : @aer_fit_setup R m l Q j.
Local Notation box := (aer_fit_box_size Z).
Local Notation D := (aer_fit_period_size Z).
Local Notation K := (aer_fit_scale_price Z).
Local Notation B := (aer_fit_band_price Z).
Local Notation K0 := (aer_fit_ring_bound Z).
Local Notation constant := (aer_fit_mass_floor Z).
Local Notation eps := (aer_fit_principal_limit Z).
Local Notation alpha := (aer_fit_slope_limit Z).
Local Notation limit := (aer_fit_step_limit Z).
Local Notation inner := ((D^+m)^-1*(constant/2)).
Local Notation A := (@aer_fit_cell_price R m l Q K0).
Local Notation beta := (@aer_fit_height_factor R j).
Local Notation update := (@aer_fit_improvement_cost R m l j B A inner eps alpha).
Local Notation sizes := (@aer_fit_pair_cost R m l eps orders B B A).
Local Notation reciprocal := (2*(2*B/inner)).
Local Notation inc := ( `|update.1*beta|).
Local Notation slope := (2*D* l%:R*inc).
Local Notation window := (2*K*inc).
Local Notation gap := ( `|B*sizes.1.2*beta|).
Local Notation moment0 := ( `|2^+(m+2)*update.2*beta^+2|).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation pos := (fun z : L => pi (set_val z)).
Local Notation base := (fun x : L => horizontal (pos x)).
Local Notation vert := (fun x : L => vertical (pos x)).
Local Notation cuts := (aer_fit_band_family Z).
Local Notation bump := (aer_fit_outer_bump Z).
Local Notation chi := (aer_fit_root_weight Z).
Local Notation c := (aer_fit_weight_square Z).
Local Notation dc := (aer_fit_weight_gradient Z).
Variables (C M r s : R).
Local Notation radius := (aer_scale_radius 2 s).
Local Notation core := [set x : L | N l (vert x) <= r].
Local Notation b0 := (fun e => M*(e/s)^+j.-1).
Local Notation valid := (@aer_fit_stored_patch R m l T p q a U V Q j J frame Z C M r s).
Local Notation patch := (ob 0 (s/4)).
Local Notation region d x := (patch `&` [set z | N m (z-x) < radius d]).
Hypotheses (mp : 0 < M) (sp : 0 < s) (cp : 0 < C)
  (tol : aer_fit_setup_limits Z C M) (jk : (3 <= J)%N).
Local Notation Y0 := (@aer_fit_pair_allowance R m j B moment0).
Local Notation K1 := (@aer_fit_pair_constant R m l j B alpha reciprocal gap Y0).
Local Notation charge := (D* l%:R*K1*(M/s^+j.-1)^+2).
Hypothesis var : allard_local_varifold V.


(** Source for [aer_fit_adjacent_radii]: blueprint eq:ce:overlap.
    The second radius is the first radius or its
    half. In both cases the change of frequencies has
    integer ratio. *)
Lemma aer_fit_adjacent_radii d i :
  i = d \/ i = d.+1 ->
  [ /\ radius i <= radius d, radius d <= 2*radius i &
    exists v : R, radius d = v*radius i /\ (v = 1 \/ v = 2) ].
Proof.
move=> cases.
have le : (d <= i)%N by case: cases=> ->; rewrite ?leqnSn ?leqnn.
split; first exact (@aer_fit_radius_order R s sp i d le).
- have pos := (andP (@aer_fit_radius R s sp d)).1.
  by case: cases=> ->; [rewrite mulr_natl mulr2n lerDl ?ltW|rewrite aer_scale_radius_step; lra].
case: cases=> ->.
- by exists 1; rewrite mul1r; split=> //; left.
by exists 2; rewrite aer_scale_radius_step [2*(_/2)]mulrCA mulfV // mulr1; split=> //; right.
Qed.

(** Source for [aer_fit_stored_overlap]: blueprint eq:ce:overlap.
    The support point furnished by the smaller ball
    controls both vertical translations. The estimate
    is uniform over all earlier choices of fits. *)
Theorem aer_fit_stored_overlap k :
  (k <= j)%N ->
  forall d i x y f g, (i = d \/ i = d.+1) -> N m (x-y) <= radius d ->
  valid d x f -> valid i y g ->
  jet (region d x) (fun z => g z-f z) k (radius d)
    ((charge+1)*(radius d)^+(2*j-1)%N).
Proof.
move=> kj d i x y f g cases near left right.
have [lo hi [v [ratio choices]]] := @aer_fit_adjacent_radii d i cases.
have [tp ts] := andP (@aer_fit_radius R s sp i).
have rp := lt_le_trans tp lo.
have [z [sz cz close]] := aer_fit_stored_point right.
have near1 : N m (horizontal z-x) <= 2*radius d.
  have tri := inner_norm_triangle (IP m) (horizontal z-y) (y-x).
  rewrite addrA subrK -[y-x]opprB inner_normN in tri.
  rewrite mulr_natl mulr2n.
  exact (le_trans tri (lerD (le_trans (ltW close) lo) near)).
have near2 : N m (horizontal z-y) <= 2*radius i.
  apply: le_trans (ltW close) _; by rewrite mulr_natl mulr2n lerDl ?ltW.
have hit1 := @aer_fit_stored_distance R m l T p q a U V Q j J frame Z C M r s
  mp sp cp d x f left z sz cz near1.
have hit2 := @aer_fit_stored_distance R m l T p q a U V Q j J frame Z C M r s
  mp sp cp i y g right z sz cz near2.
have lip1 := @aer_fit_stored_slope R m l T p q a U V Q j J frame Z C M r s
  mp sp jk d x f left.
have lip2 := @aer_fit_stored_slope R m l T p q a U V Q j J frame Z C M r s
  mp sp jk i y g right.
have [_ mf _ _ _] := aer_fit_stored_data left.
have [_ mg _ _ _] := aer_fit_stored_data right.
have [up um] := andP (@aer_fit_relative_size R j M s (radius i) mp tp ts).
have hp : 0 <= b0 (radius i) <= 1 by rewrite (ltW up) (le_trans um (aer_fit_tolerance_unit tol)).
have oa := @metric_open_ball_open R (X m) 0 (s/4).
have open0 := @aer_fit_cell_region R m patch x (radius d) oa.
have inside := @aer_fit_cell_interior R m _ open0.
have ball u (hx : region d x u) : N m (u-x) <= radius d := ltW hx.2.
have [_ dp _ sn _] := aer_fit_setup_bounds Z.
have order := aer_fit_setup_order Z.
have jp := leq_trans (leq_trans (isT : (1 <= 4)%N) (leq_addl m 4)) order.
have bound := @aer_fit_pair_measured R m l T p q frame j D cuts bump B A inner
  eps limit alpha order dp (aer_fit_setup_family Z) (aer_fit_setup_parameters Z)
  reciprocal gap moment0 f g x y (radius d) (radius i) s M k (region d x)
  tp lo hi near (aer_fit_setup_large Z) jp kj mf mg inside ball L V base vert core
  chi c dc K0 v A sizes.1.1 var.1 ratio choices (aer_fit_setup_room Z)
  (aer_fit_setup_ring Z) (normr_ge0 _) (normr_ge0 _) hp (aer_fit_stored_pair left)
  (aer_fit_stored_pair right) box (slope*M) (C*M) (window*M) (aer_fit_setup_wide Z)
  (mulr_ge0 sn (ltW mp)) (mulr_ge0 (ltW cp) (ltW mp)) (aer_fit_tolerance_overlap tol)
  lip1 lip2 (aer_fit_stored_control left) (aer_fit_stored_control right)
  (horizontal z) (vertical z) (ltW close) hit1 hit2.
have kn : 0 <= K1 by rewrite /aer_fit_pair_constant addr_ge0 ?normr_ge0.
have cn : 0 <= charge := mulr_ge0 (mulr_ge0 (mulr_ge0 (ltW dp) (ler0n R l)) kn)
  (sqr_ge0 _).
have nonneg := exprn_ge0 (2*j-1)%N (ltW rp).
have one : charge <= charge+1 by rewrite lerDl.
have self : 0 < radius d <= radius d by rewrite rp lexx.
exact (aer_glued_jet_monotone bound self (mulr_ge0 cn nonneg) (ler_wpM2r nonneg one)).
Qed.
End FitStoredOverlap.
