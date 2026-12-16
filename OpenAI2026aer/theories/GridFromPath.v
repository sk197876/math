(** OpenAI (2026), Section 6. From a traversal to a terminal cube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward MeasureRestriction
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  InwardSignedEstimate InwardHigher ChartVariation.
From Federer Require Import EuclideanRectangularAdjoint NormalConeUP InnerConvex CoveringFamilyUP.

From OpenAI2026aer Require Import InwardSignedCentre ContactInterior
  ContactCombination ContactFarHeight InwardSignedWeight NearHitRates
  SeparationGroups SeparationScale HeightCoordinates ConfigurationFibre.
From Federer Require Import MetricClosedBalls RealExponentialUP RealExponentialSealed
  RealPower.
From mathcomp Require Import finmap cardinality.

From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import RealMetricBackground StieltjesDistributionFunction.
From OpenAI2026aer Require Import BaseDilation ContactPlacement ContactWeight
  ContactGaussian ContactHeatKernel ContactBorelSource ContactTransfer
  GaussianCutoff ExcessWitness ExcessRun FluxWindow FluxPlacement GridReverse.
From Federer Require Import EuclideanLebesgueDimensions RealExponentialLaws.
From OpenAI2026aer Require Import GridScale GridForest GridShifts GridBorel
  GridVolume GridDensity GridPacked ChargeRadius FluxPhysical ExcessOutput
  GridStrongRoute ExcessPath.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridFromPath.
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
Local Notation Z0 := (R_n R (n-m)%N).
Local Notation hZ := (@euclidean_inner_productP R (n-m)%N).
Local Notation BZ := (@euclidean_inner_product R (n-m)%N).
Local Notation NZ := (inner_norm hZ).
Local Notation ZV := (Hom Z0 E).
Local Notation oz := (@euclidean_operator_norm R (n-m)%N n).
Local Notation gz := (@euclidean_operator_norm_is_norm R (n-m)%N n).
Local Notation adj := (@euclidean_rectangular_adjoint R (n-m)%N n).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation ob := (@metric_open_ball R Y).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation mid := (@aer_contact_midpoint R m (16*1)).
Local Notation shift := (@aer_contact_displacement R m 0 1).
Local Notation avg := (@aer_contact_average R m (@aer_contact_gaussian R m (16*1))).
Local Notation val0 := (@radon_value R Y).
Local Notation d0 := (n-m)%N.

Local Notation laws := (@RealExponential.laws R).
Local Notation label := ({ffun 'I_m -> int}).
Local Notation id0 := [the countType of (nat * label)%type].
Local Notation grids := [the finType of {ffun 'I_m -> 'I_3}].
Local Notation shifts := (@aer_grid_shift m).
Local Notation cubes := (fun t => @aer_grid_cube R m (shifts t)).
Local Notation dn mu := (fun t => @aer_grid_density R m mu (shifts t)).
Local Notation spread mu := (@aer_grid_spread R Y id0 grids cubes (dn mu) mu).
Local Notation factor := (@aer_charge_radius R m 2 1).

Variables (curved : bool) (j q : nat) (k L2 C C0 c0 Q0 : R).

(** Source for [aer_grid_from_path]: blueprint pk:completion.
    Use the output of the traversal in Section 5 with
    a single choice of constants for every contact.
    The enlarged ball has radius proportional to the
    first threshold radius v. *)
Definition aer_grid_from_path (k0 : nat) (eps b0 : R) :=
  forall (S U W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E)
    (tube : @aer_nearest_tube R n m S U k) (Xi : E -> J) (D : E -> H)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (rho : set Y -> \bar R) (y : Y) (l : R)
    (Z : T -> ZV) (DZ : T -> Hom T ZV)
    (x : Y) (v b T0 F0 B1 : R),
  aer_selection_tube k S Xi D curved V P ->
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  open W -> open A -> is_inner_convex A -> psi @` A = S ->
  compact K -> K `<=` A ->
  (forall z, A z -> k* NT z <= 1/6) ->
  norm_class GT GN A psi j -> cls A psi j k ->
  aer_contact_interior_reference A psi k ->
  is_norm_class_one_field NT oz A Z DZ ->
  (forall x, A x -> range (Z x) = inner_normal_cone N B S (psi x)) ->
  (forall x, A x -> forall v w, B (Z x v) (Z x w) = BZ v w) ->
  (forall x, A x -> forall u v,
    N (DZ x u v) <= k* NT u* NZ v) ->
  aer_chart_variation S V K phi psi q rho ->
  (forall z, (U `&` measure_support (@local_varifold_weight R n m U V)) z ->
    k* N (z-point S z) <= 1/16) ->
  0 < l -> l <= 1 -> k* l <= 1 -> cb y (4* l) `<=` K -> mdist mid x <= 1 ->
  0 < T0 -> log0 T0 <= F0 -> exp0 b <= 1 ->
  0 < v -> 16 <= F0^+2 -> b0 <= B1 -> B1 <= T0 ->
  let Z1 := fun x => adj (Z (phi x)) in
  let F := fun v : bundle U => point S (pt (set_val v)) in
  let proj := fun w : bundle U -> R =>
    measure_pushforward F (measure_with_density V (real_total_integrand w)) in
  let coord := fun mu => measure_pushforward (phi : X -> Y)
    (measure_restrict mu (psi @` K)) in
  let tilt := coord (proj (aer_tube_tilt tube)) in
  let cost := coord (proj (@aer_tube_weight R n m S U Xi D curved)) in
  let total := @aer_contact_total R Y rho tilt cost in
  let mu := @aer_flux_placed R m y l total in
  is_measure tilt -> is_measure cost -> @aer_contact_finite_measure R Y mu ->
  @aer_excess_output R n m S U K phi psi k tube V (aer_height_coordinates S Z1)
    y l tilt mu x v b T0 F0 B1 eps C C0 c0 Q0 L2 ->
  forall region, spread mu B1 eps k0 region -> cb x (factor* v) `<=` region.

(** Source for [aer_grid_from_path_uniform]: blueprint pk:completion,
    eq:pk:flux-lower and eq:pk:all-contact-bound. *)
Theorem aer_grid_from_path_uniform (k0 : nat) (eps b : R) :
    1 <= C0 -> 0 < c0 -> 0 < C -> 20* C0 <= Q0 -> 0 < eps <= 1 ->
    @aer_flux_physical R n m curved j q k 10 L2 k0 eps b ->
    exists b0, 1 < b0 /\ aer_grid_from_path k0 eps b0.
Proof.
move=> c1 cp pos fee ep physical.
have [r [r1 route]] := @aer_grid_strong_route R m C0 c0 C eps c1 cp pos ep.
exists (Num.max b r); split; first by rewrite lt_max r1 orbT.
move=> S U W A K phi psi tube Xi D V P rho y l Z DZ x v b1 T0 F0 B1
  geo chart ow oa convex image ck ka narrow reg high ref0 dg normal iso der
  var thin lp l1 kl room near tp logT roof vp f2 late bt
  Z1 F proj coord tilt cost total mu mt mc fm output region take.
move: late; rewrite ge_max=> /andP[bB rb].
move: output => [multi [tb [te [e [A2 [I [Z2 [dA [dZ [D0 [Y0 [H0 [f
  [end0 [start [run [path [single [cont [cf [one [off supply]]]]]]]]]]]]]]]]]]]]]].
pose a := log0 v.
pose h := fun t => 2* t-log0 (I t).
have p2 : (2 <= 20)%N by [].
have k4 : (4:R) <= 10 by rewrite ler_nat.
have low := (andP (aer_excess_times path)).1.
have used := route multi 20 a tb te (F0^+2) B1 10 C Q0 h I A2 Z2 dA dZ D0 Y0 H0
  k0 x mu p2 f2 rb k4 fee (lexx _) start path single.
rewrite -[v](real_exponential_logarithm laws vp).
apply: (used _ region take)=> t band size lo hi.
have [double witness] := supply t band size lo hi.
have it : a <= t <= e by rewrite (le_trans low (andP band).1) (le_trans (andP band).2 end0).
have add : B1 <= B1+1 by rewrite lerDl ler01.
have bound := le_trans add (ltW (andP size).1).
exact (physical S U W A K phi psi tube Xi D V P rho y l Z DZ x f a b1 T0
  (F0^+2) F0 e t B1 A2 I geo chart ow oa convex image ck ka narrow reg high
  ref0 dg normal iso der var thin lp l1 kl room near tp logT roof it bB bt bound
  cont cf one off mt mc fm run double witness).
Qed.
End GridFromPath.
