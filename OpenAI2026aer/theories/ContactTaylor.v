(** OpenAI (2026), proof of Proposition 4.3.
    Remainder in the linear approximation of the chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormMetricScaleContinuity RealMetricBackground
  ContinuousMultilinearOne NormHigherDifferentialFirst NormOperatorNormUP
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  NormRegularityOperations ContinuousOperatorUP ScalarNormalizationRegularity
  NormRegularityLocal FiniteNormMetricCompactness HomSpaceNormTopology InnerNormInequalities.
From Federer Require Import InnerConvex InnerNormDifferential
  NormConvexHullDiameter NormDifferentialSubtraction NormDifferentialConvexBound.
From OpenAI2026aer Require Import InwardHigher ContactSlope ContactInterior.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ContactTaylor.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R m n)).
Local Notation space := (real_norm_metric_space GO).

Local Notation X := (inner_metric_space hA).
Local Notation cls := (@aer_inward_derivatives R E V N NV GN GV).
Variables (A : set X) (psi : E -> V) (M : E -> H) (j : nat) (k : R).
Hypotheses (jp : (2 <= j)%N) (kn : 0 <= k) (convex : is_inner_convex A)
  (reg : norm_class GN GV A psi j) (high : cls A psi j k)
  (dm : forall z, A z -> has_norm_differential N NV A psi z (M z)).

(** Source for [aer_contact_taylor]: blueprint eq:st:centre
    and lt:config. Subtract the tangent map at u. The first
    differential of the difference has norm at most k times
    the length of the chord throughout the closed ball at u. *)
Lemma aer_contact_taylor (u v : X) :
    A u -> A v ->
    NV (psi v-psi u-M u (v-u)) <= k*N (v-u)*N (v-u).
Proof.
move=> au av.
pose d := N (v-u).
pose F := fun z => psi z-M u z.
pose D := A `&` [set z : X | N (z-u) <= d].
have dn := inner_norm_nonnegative hA (v-u).
have du : D u by split=> //; change (is_true (N (u-u) <= d)); rewrite subrr inner_norm0.
have dv : D v by split=> //; exact (lexx _).
have cd : is_inner_convex D.
  move=> x y [ax dx] [ay dy] t tn ts; split.
  - exact (@convex _ _ ax ay _ tn ts).
  exact (@norm_ball_inner_convex R E N GN u d x y dx dy t tn ts).
have bd z (dz : D z) : exists L : H, has_norm_differential N NV A F z L /\
    forall w, NV (L w) <= k*d*N w.
  have linear := norm_differential_linear GN GV (norm_differential_interior (@dm _ dz.1))
    (norm_differential_bounded (@dm _ au)).
  exists (M z-M u); split; first exact (norm_differential_subtract GN GV (@dm _ dz.1) linear).
  move=> w; rewrite (linB (hom_eval_linear _)).
  apply: (le_trans (@aer_contact_slope R E V N NV GN GV A psi j k M
    jp kn convex reg high dm z u dz.1 au w)).
  exact (ler_wpM2r (inner_norm_nonnegative hA _) (ler_wpM2l kn dz.2)).
have le := @norm_differential_convex_bound R E V N NV GN GV A D F (k*d)
  cd (mulr_ge0 kn dn) bd v u dv du.
by rewrite /F opprD addrACA -(opprD (M u v)) -(linB (hom_linear _)) in le.
Qed.

Hypotheses (metric : aer_contact_interior_metric A psi k)
  (narrow : forall z, A z -> k*N z <= 1/6).

(** Source for [aer_contact_chart_distance]: blueprint
    eq:st:centre and lt:config. The metric error at u
    costs one sixth, and the remainder costs one third. *)
Theorem aer_contact_chart_distance (u v : X) :
    A u -> A v ->
    N (v-u)/2 <= NV (psi v-psi u) /\ NV (psi v-psi u) <= 2*N (v-u).
Proof.
move=> au av.
have tri := inner_norm_triangle hA v (-u).
rewrite inner_normN in tri.
have small := ler_wpM2l kn tri.
rewrite mulrDr in small.
have size := le_trans small (lerD (@narrow _ av) (@narrow _ au)).
have dn := inner_norm_nonnegative hA (v-u).
have rem := le_trans (inner_norm_reverse_triangle hB _ _) (@aer_contact_taylor u v au av).
have bound := le_trans rem (ler_wpM2r dn size).
have [P [dp est]] := @metric _ au.
rewrite (norm_differential_unique GN GV dp (@dm _ au)) in est.
have err := le_trans (est (v-u)) (ler_wpM2r dn (@narrow _ au)).
rewrite ler_norml in bound; rewrite ler_norml in err.
have [lo hi] := andP bound; have [low up] := andP err.
by split; lra.
Qed.
End ContactTaylor.
