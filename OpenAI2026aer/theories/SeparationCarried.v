(** OpenAI (2026), Proposition 4.3. The configuration
    on a child ball and its distance from the initial list. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness MetricDensities MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From OpenAI2026aer Require Import DensityCount FibreEntries.

From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureFiniteUnionBound.
From OpenAI2026aer Require Import DensityEntries ListMatching FibrePermutation ConfigurationFibre.

From Federer Require Import CoveringFamilyUP.
From OpenAI2026aer Require Import NormalList SeparationOverlap SeparationChain ConfigurationRefinement.
From Federer Require Import MetricClosedBalls RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SeparationTransport SeparationAllowance SeparationMotion.
From OpenAI2026aer Require Import SeparationPropagation SeparationEnvelope SeparationDepth
  SeparationFloor SeparationLineage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationCarried.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V : set L -> \bar R.
Variables (p : X -> X) (D : X -> Hom E E).
Variables (j q : nat) (g : X -> R_n R j).
Local Notation listQ := ('I_q -> R_n R j)%type.

Variable nu : set X -> \bar R.
Hypothesis mm : is_measure nu.
Local Notation maj := (aer_majority_configuration V p D g nu).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Y0 := [the metricType R of Y].
Local Notation ball := (@metric_closed_ball R Y0).
Local Notation exp := (@RealExponential.exponential R).
Variables (psi : Y -> X) (h H delta C b T c : R).
Local Notation A x u := (psi @` (@metric_open_ball R Y0 x u)).
Local Notation e := (@aer_separation_tolerance R C b T).
Local Notation w := (exp b*Num.sqrt (exp (-T))).
Variables (x y : Y) (r s : R).
Local Notation inside z u :=
  (ball z (4*u) `<=` (ball x (4*r) `&` ball y (8*u))).

Variables (Z : set Y) (tau : set Y -> \bar R) (a D0 J b0 : R) (u : listQ).
Local Notation good :=
  (fun z t (v : listQ) => maj (A z (c*t)) v e delta).
Local Notation node :=
  (@aer_separation_node R m j q Z tau a D0 J b0 T w good u).
Local Notation rb := (@aer_separation_bottom R b0 T).
Local Notation env := (@aer_separation_envelope R J T).
Local Notation mass z t := ((a%:E * tau (ball z (4*t)%R))%E).
Local Notation size :=
  (fun (z : Y) (t : R) => (nu (A z (c*t)) <= (H*(c*t)^+m)%:E)%E /\
   forall v, 0 < v -> 2*v <= c*t -> ((h*v^+m)%:E <= nu (A z v))%E).

(** Source for [aer_separation_carried]: blueprint
    eq:ct:node-hypotheses and eq:ct:motion-budget. The
    parameter b of the motion is measured in the height
    coordinates. The parameter b0 fixes the stopping
    scale in the rescaled base. *)
Theorem aer_separation_carried (i : nat) :
  0 <= H -> 0 < delta -> 2*H*4^+m*delta < h ->
  0 <= C -> 1 <= T -> 0 < c <= 1 ->
  2*((c/16)^-1+1)*C <= T ->
  node i x r -> mdist x y <= 2*r ->
  exp (-T) <= s -> 2*s <= r -> rb/T^+2 <= s ->
  (forall z t, s <= t <= r -> inside z t ->
    [ /\ (mass z t <= (D0*t^+m*env ((2*i)%N).+2 t)%:E)%E,
         size z t & exists v, good z t v ]) ->
  node i.+1 y s.
Proof.
move=> hn dp small cn t1 span high state near low sr cap chain.
have [/andP[_ r1] _ _ _ _] := state.
have sp := lt_le_trans (real_exponential_positive (@RealExponential.laws R) _) low.
have le : s <= r by lra.
have fit : inside y s.
  move=> z hz; split.
  - apply: (le_trans (metric_triangle x y z)).
    by apply: (le_trans (lerD near hz)); lra.
  by apply: (le_trans hz); rewrite (ler_pM2r sp) ler_nat.
have [bill _ [v stop]] := chain y s (introT andP (conj (lexx _) le)) fit.
apply: (@aer_separation_descendant R m j q Z tau a D0 J b0 T w good u i
  x y r s state near sp sr cap bill).
move=> v0 start; exists v; split=> //.
apply: (@aer_separation_propagation R n m U V p D j q g nu mm
  psi h H delta C b T c x y r s v0 v hn dp small cn t1 span high low sr r1
  near start stop).
move=> z t st room; have [_ [upper lower] config] := chain z t st room.
by split.
Qed.
End SeparationCarried.
