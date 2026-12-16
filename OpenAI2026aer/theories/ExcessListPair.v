(** OpenAI (2026), Section 5.4. The list at the Gaussian scale and its enlargement. *)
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
From OpenAI2026aer Require Import NormalList SeparationOverlap.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import ExcessConcentric ExcessAdjusted.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessListPair.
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
Variables (h H delta : R) (Y : metricType R) (psi : Y -> X).
Local Notation A x u := (psi @` (@metric_open_ball R Y x u)).
Hypotheses (hn : 0 <= H) (dp : 0 < delta) (small : 2*H*4^+m*delta < h).

Local Notation exp0 := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation adj := (@aer_excess_adjusted R).
Local Notation good := (@aer_excess_concentric R n m U V p D j q g nu h H delta Y psi).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation Z := (inner_metric_space hZ).
Variables (x : Y) (l s C : R) (a : R).
Local Notation d := (exp0 (-adj a)).
Local Notation J := (s^+2*exp0 (-a)).
Local Notation gap := (8*C*a^+9*Num.sqrt J).
Local Notation r := (fun z => l*(z*s)).
Local Notation scale := (fun u : listQ => (fun i => (l^-1 *: u i : Z))).
Hypotheses (lp : 0 < l) (sp : 0 < s) (cn : 0 <= C) (one : 1 <= a).

(** Source for [aer_excess_list_tolerance]: blueprint ex:barrier.
    Express the physical tolerance in terms of the envelope. *)
Lemma aer_excess_list_tolerance M :
    0 <= M -> C*(l*s)*Num.sqrt (M*exp0 (-a)) =
      l*(C*Num.sqrt M*Num.sqrt J).
Proof.
move=> mn.
by rewrite (@sqrtrM R M _ mn) (@sqrtrM R _ _ (sqr_ge0 s)) sqrtr_sqr
  (gtr0_norm sp); ring.
Qed.

(** Source for [aer_excess_list_pair]: blueprint eq:ex:rough-height
    and ex:initialization. The polynomial loss comes from
    the enlarged radius and the adjusted cost. *)
Theorem aer_excess_list_pair d1 (u v : listQ) :
    d1 <= d ->
    good x (l*s) u (C*(l*s)*Num.sqrt d1) ->
    good x (r (2*a)) v (C*r (2*a)*Num.sqrt d) ->
    (forall z, 1 <= z <= 2*a -> exists w, good x (r z) w (C*r z*Num.sqrt d)) ->
    aer_matches (scale u) (scale v) gap.
Proof.
move=> price first last family.
pose c := C*(l*s)*Num.sqrt d.
have wide : 1 <= 2*a by move: one; lra.
have vp := mulr_gt0 lp sp.
have coeff := mulr_ge0 cn (ltW vp).
have cost : C*(l*s)*Num.sqrt d1 <= c := ler_wpM2l coeff (ler_wsqrtr price).
have cp : 0 <= c := mulr_ge0 coeff (sqrtr_ge0 _).
have eqr z : r z = z*(l*s) by ring.
have eqc z : C*r z*Num.sqrt d = z*c by rewrite /c; ring.
have lists z (iz : 1 <= z <= 2*a) : exists w, good x (z*(l*s)) w (z*c).
  by have [w hit] := family z iz; rewrite eqc eqr in hit; exists w.
rewrite eqc eqr in last.
have [sigma match0] := @aer_excess_concentric_chain R n m U V p D j q g nu mm
  h H delta Y psi hn dp small x (l*s) u _ c v (2*a) vp wide cp cost first last lists.
have identity : 4*(2*a*c) = l*gap.
  rewrite /c (aer_excess_adjusted_radius (lt_le_trans ltr01 one))
    (@sqrtrM R _ _ (sqr_ge0 s)) sqrtr_sqr (gtr0_norm sp).
  by rewrite [a^+9]exprS; ring.
exists sigma=> i.
rewrite -scalerBr inner_normZ normfV (gtr0_norm lp)
  mulrC ler_pdivrMr // [gap* l]mulrC -identity.
exact (match0 i).
Qed.
End ExcessListPair.
