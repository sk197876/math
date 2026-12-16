(** OpenAI (2026), Lemma 8.1. The two charges on a common covering. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  RadialWeights BaseDistance InwardChartRadius InwardCutoffProfile InwardWeightEstimate
  InwardCollarDepth InwardMesh InwardCover InwardCellWeights InwardChartFamily
  InwardFamilyEnergy InwardAggregate ProjectedComparison.
From Federer Require Import CoveringFamilyUP MeasureRestriction.
From Allard Require Import AllardLocalLimitStationary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardBundleEnergy.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Variable k : R.
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation nu := (measure_pushforward p weight).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D true).
Local Notation tau := (fun Z => (proj tilt Z + proj ref Z)%E).
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation patch y r := (psi @` (ob y r)).
Hypotheses (geo : aer_selection_tube k S Xi D true V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A).
Local Notation carrier := (U `&` measure_support weight).
Local Notation back := (aer_chart_lift phi psi Q).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (r h L : R) (d : nat) (M : R).
Local Notation t := (aer_inward_interior r h).
Local Notation l := (aer_inward_mesh r h L).
Variables (a : nat) (z : 'I_a -> Y) (f df : R -> R).
Hypotheses (rp : 0 < r) (hp : 0 < h) (tiny : 8*h <= 1) (large : 1 <= L)
  (profile : aer_inward_profile f df M)
  (cover : aer_inward_cover r t l L z) (room : 20 <= L).
Local Notation mesh := (@aer_inward_mesh_size R r h L rp hp tiny large).
Variables (s rho : X -> R) (u : X -> X).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho)
  (in0 : forall x, NT x < r -> Q x).
Local Notation space0 := (@aer_inward_family_room R m n r h L a z
  rp hp tiny large cover S W A Q phi psi chart U s rho u dist normal in0 qa room).
Local Notation wide i := (ob (z i) (5* l)).
Local Notation outer i := (patch (z i) (4*(5* l))).
Local Notation v := (@aer_inward_cell_test R m r h L d M a z f).
Local Notation signed := (@aer_inward_cell_signed R m r h L d M a z f df
  rp hp tiny large profile cover).
Hypotheses (far : forall y, S y -> ~ W y -> r^+2 <= s y) (dp : (0 < d)%N).
Local Notation G := (@aer_inward_weight_constant R m L d M).
Local Notation H0 := ((4*(L+1))^+m*2^+d).
Local Notation w := (fun i => aer_phi d r (NT (z i)^+2)).
Variable a0 : R.
Local Notation scale := (a0*r^+2).
Local Notation poly y := (aer_phi d r (s y)).
Local Notation patch0 := (psi @` Q).
Local Notation W0 i := (scale*G*w i).
Local Notation total g e := (int V (fun x => r^+2*(a0*poly (F x)*g x)) e).
Local Notation charge g e y := (let z0 := y in
  (forall i, 0 <= z0 i /\ int (proj g) (back (v i)) (z0 i)) /\
  (\sum_i W0 i*z0 i) <= e).
Hypothesis an : 0 <= a0.


(** Source for [aer_inward_bundle_energy]: blueprint eq:in:bulkvariation
    and eq:in:bulksigned. Properness supplies one compact set
    above the coordinate patch. Apply both covering estimates
    to the same weighted image of the varifold. *)
Theorem aer_inward_bundle_energy (g : bundle U -> line) (e : R) :
  (forall x, 0 <= g x) -> continuous g -> total g e ->
  (exists x : 'I_a -> R,
    (forall i, 0 <= x i /\ proj g (outer i) = (x i)%:E) /\
    (\sum_i scale*w i*x i) <= H0*e) /\
  exists y : 'I_a -> R, charge g e y.
Proof.
move=> gn cg val0.
have [_ [_ [_ [_ [_ [integral [_ [proper smooth]]]]]]]] := geo.
pose pos := (fun x : bundle U => pt (set_val x)).
pose B0 := (carrier `&` (p @^-1` patch0))%classic.
have ps : patch0 `<=` S.
  by move=> _ [x qx <-]; exact (norm_coordinate_backward_membership chart (@qa _ qx)).1.
have bu : B0 `<=` U by move=> x [[ux _] _].
have pre := @allard_local_compact_preimage R n m U B0
  (proper patch0 (aer_chart_compact_image chart cq qa) ps) bu.
have keep x (sx : measure_support V x) (hit : patch0 (F x)) : B0 (pos x).
  exact (conj (@aer_bundle_support R n m U V integral.1 x sx) hit).
have cf : continuous F := aer_projected_continuous smooth.
have into x : S (F x) := aer_tube_range tube (set_valP x).
have sn := mulr_ge0 an (sqr_ge0 r).
have val : int V (fun x => scale*poly (F x)*g x) e.
  have eqn x : scale*poly (F x)*g x = r^+2*(a0*poly (F x)*g x) by ring.
  by rewrite (funext eqn).
split.
- exact (@aer_inward_family_energy R m n r h L d a z rp hp tiny large cover
    S W A Q phi psi chart U s rho u dist normal far in0 qa room
    (bundle U) V F g (pos @^-1` B0) cq integral.1.1 integral.1.2 cf into gn cg pre keep
    scale e sn val).
exact (@aer_inward_family_charge R m n r h L d M a z f df rp hp tiny large profile cover
  S W A Q phi psi chart U s rho u dist normal far in0 qa dp
  (bundle U) V F g (pos @^-1` B0) cq integral.1.1 integral.1.2 cf into gn cg pre keep
  scale e sn val).
Qed.

(** Source for [aer_inward_bundle_charges]: blueprint eq:in:bulksigned.
    Add the tilt and reference measures on the enlarged balls
    and retain their separate integrals against the weights. *)
Theorem aer_inward_bundle_charges (E0 Z0 e : R) :
  total tilt E0 -> total ref Z0 ->
  (forall i, (tau (outer i) <= (e* l^+m)%:E)%E) ->
  exists x y t : 'I_a -> R,
    [ /\ (forall i, 0 <= x i <= e* l^+m), (forall i, tau (outer i) = (x i)%:E),
      (\sum_i scale*w i*x i) <= H0*(E0+Z0), charge tilt E0 y & charge ref Z0 t ].
Proof.
move=> te tz small.
have [high [tensor [dh _]]] := geo.
have [[x [ex sx]] [y cy]] := aer_inward_bundle_energy (aer_tube_tilt_nonnegative tube)
  (@aer_tube_tilt_continuous R n m S U k tube) te.
have [[u0 [eu su]] [w0 cw]] := aer_inward_bundle_energy
  (@aer_tube_weight_nonnegative R n m S U Xi D true)
  (@aer_tube_weight_continuous R n m S U k tube Xi D true high tensor dh) tz.
have [nn eqn sum] := @aer_inward_joint_charges R m a r l a0 E0 Z0 w x u0
  X (proj tilt) (proj ref) (fun i => outer i) H0 e ex eu small sx su.
by exists (fun i => x i+u0 i),y,w0; split.
Qed.
End InwardBundleEnergy.
