(** OpenAI (2026), Proposition 4.3. The mass of a cell
    along the comparison chain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  NonnegativeSumSupport.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  MeasureRestriction TopologicalBorel RealTotalCharacteristicBounds.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactTransfer ContactBorelSource ContactMeasure
  ContactRoom ContactGaussianComparison ContactThreshold.
From OpenAI2026aer Require Import ContactRadial.

From OpenAI2026aer Require Import ContactBad SeparationEnvelope SeparationMesh
  SeparationReach SeparationDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationCellMass.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation G s := (@aer_gaussian R V 0 s n).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (@real_power R (2*pi) (-(n%:R/2))).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation ball := (@metric_closed_ball R V).
Variable l : R.
Local Notation K := (@aer_contact_gaussian R n l).
Local Notation measure := (set X -> \bar R).
Local Notation F := (@aer_contact_average R n K).
Local Notation cube := (@aer_contact_cube R n l).
Local Notation room := (@aer_contact_room R n l).
Variables (N J T C r s : R) (i : nat).
Local Notation a := (@aer_contact_ball_constant R n).
Local Notation g := (@aer_separation_envelope R J T).
Local Notation pow := (@real_power R).
Local Notation h := (@aer_separation_mesh R T s).
Variables (mu : measure) (x : X).
Hypotheses (lp : 0 < l) (fm : @aer_contact_finite_measure R V mu)
  (high : 40 <= T) (cn : 0 <= C) (gain : 4*N*n%:R+1 <= J)
  (growth : 4*n%:R+1 <= J) (sp : 0 < s) (norm : 2^+n*2 <= a*C)
  (total : fine (mu setT) <= C*r^+n*g i r)
  (upper : forall v, s <= v <= r/pow T (4*N) -> F mu (x,v) <= 2^+n*(2*g i.+1 v)).

(** Source for [aer_separation_cell_mass]: blueprint
    eq:ct:contact-envelope and eq:ct:cell-density. The set
    need not be a ball or even measurable. *)
Theorem aer_separation_cell_mass (y : X) (u : R) (D : set X) :
  mdist x y <= T*s -> h <= u -> u <= r -> D `<=` ball y (20*u) ->
  (mu D <= (C*u^+n*g i.+2 u)%:E)%E.
Proof.
move=> near low ur inside.
have t1 : 1 <= T by move: high; lra.
have tp := lt_le_trans ltr01 t1.
have up := lt_le_trans (divr_gt0 sp (exprn_gt0 2 tp)) low.
have fit := @aer_separation_reach R T s u high sp low.
have size : s <= T^+4*u.
  apply: (le_trans (ler_peMl (ltW sp) t1)); apply: le_trans fit.
  by rewrite lerDl mulr_ge0 ?ltW.
have sub : D `<=` ball x (T^+4*u).
  move=> z dz; apply: (le_trans (metric_triangle x y z)).
  exact (le_trans (lerD near (inside _ dz)) fit).
have ap := @aer_contact_ball_constant_pos R n.
have cover := @aer_contact_mass_mono R V mu fm _ _ sub.
have lower := @aer_contact_ball_mass R n l lp x (T^+4*u)
  (mulr_gt0 (exprn_gt0 4 tp) up) mu fm.
rewrite -(@aer_contact_finite_value R V mu fm D) lee_fin.
exact (@aer_separation_cell_density R n N J T C t1 cn gain i u r s a
  (fine (mu D)) (fine (mu setT)) (fun v => F mu (x,v))
  growth up ur size ap norm total (le_trans (ler_wpM2l (ltW ap) cover) lower)
  (@aer_contact_mass_mono R V mu fm _ _ (subsetT _)) upper).
Qed.
End SeparationCellMass.
