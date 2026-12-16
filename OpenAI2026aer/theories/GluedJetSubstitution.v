(** OpenAI (2026), Proposition 7.3. A smooth function of two graph derivatives *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormClassHigherFields NormRegularityOperations NormRegularityLocal
  NormHigherDifferentialLocal NormHigherDifferentialArithmetic NormHigherDifferentialConstant
  NormHigherDifferentialFiniteSums.

From Federer Require Import NormOperatorNormUP.
From OpenAI2026aer Require Import OperatorCalculus GluedJet.
From Federer Require Import NormDifferentialArithmetic NormDifferentialSubtraction.
From OpenAI2026aer Require Import GluedJetEvaluation GluedProduct.
From Federer Require Import LinearBasis HomSpaceNormTopology ProductFiniteBasis.
From OpenAI2026aer Require Import GluedJetPair GluedSubstitution.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedJetSubstitution.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation H := (Hom X Y).
Local Notation J := (Hom X H).
Local Notation jet := (@aer_glued_jet R X Y NX NY gx gy).
Variables (ON : H -> R) (OJ : J -> R).
Hypotheses (go : is_real_norm ON) (gj : is_real_norm OJ)
  (op : forall L, is_norm_operator_norm NX NY L (ON L))
  (oj : forall L, is_norm_operator_norm NX ON L (OJ L)).
Local Notation P := [the lmodType R of (H*J)%type].
Local Notation N := (@aer_glued_product_norm R H J ON OJ).
Local Notation GN := (@aer_glued_product_metric R H J ON OJ go gj).
Local Notation T := (Hom X J).
Variables (d m : nat) (e : 'I_d -> X) (b : 'I_m -> Y)
  (he : is_basis e) (hb : is_basis b).
Variables (V : lmodType R) (NV : V -> R) (gv : is_real_norm NV) (F : P -> V).
Local Notation fields := (@aer_glued_fields R X Y NX NY gx ON OJ go gj).
Variables (A : set X) (f : X -> Y) (L : X -> H) (M : X -> J) (D : X -> T).
Local Notation data := (fun x => (L x,M x)).


(** Source for [aer_glued_jet_basis]: blueprint ce:center,
    eq:ce:geometry. The product of the two spaces of linear maps
    has a finite basis. *)
Lemma aer_glued_jet_basis : exists j, exists w : 'I_j -> P, is_basis w.
Proof.
have [r [a ha]] := @hom_space_finite_basis R X Y d e he m b hb.
have [s [c hc]] := @hom_space_finite_basis R X H d e he r a ha.
exists (r+s)%N, (cartesian_basis a c); exact (cartesian_basisP ha hc).
Qed.

(** Source for [aer_glued_jet_substitution]: blueprint ce:center,
    eq:ce:geometry. The same constant works for every comparison
    graph in a sufficiently small neighbourhood. *)
Theorem aer_glued_jet_substitution :
  A 0 -> fields A f L M D -> norm_class GN gv setT F 2%N ->
  exists (dF : X -> Hom X V) (K t : R),
    [ /\ 0 < K, 0 < t,
      (forall z, A z -> has_norm_differential NX NV A (fun x => F (data x)) z (dF z)) &
      forall B g L0 M0 D0 k r C a,
        fields B g L0 M0 D0 -> (forall x, B x -> F (L0 x,M0 x) = 0) ->
        (3 <= k)%N -> 0 < r <= 1 -> 0 <= C -> B `<=` A -> B a ->
        jet B (fun x => f x-g x) k r C -> NX a < t -> 2*(C/r^+3) < t ->
        NV (F (data a)) <= K*(2*(C/r^+3)) /\
          forall v, NV (dF a v) <= K*(2*(C/r^+3))*NX v ].
Proof.
move=> origin fd cf.
have [j [w hw]] := aer_glued_jet_basis.
have [cl dl] := aer_glued_field_pair fd.
have [dF [K [t [kp tp df compare]]]] :=
  @aer_glued_substitution R P V N NV GN gv j w hw X NX gx d e he
    A data F origin cl cf.
exists dF,K,t; split=> // B g L0 M0 D0 k r C a fg zero k3 rp cp ba aa diff low tiny.
have [cm dm] := aer_glued_field_pair fg.
have [one two] := @aer_glued_field_difference R X Y NX NY gx gy ON OJ go gj op oj
  A B f L M D g L0 M0 D0 k r C a fd fg k3 rp cp ba aa diff.
have pos := mulr_ge0 (ler0n R 2) (divr_ge0 cp (exprn_ge0 3 (ltW (andP rp).1))).
exact (compare a _ (ba _ aa) low (introT andP (conj pos tiny)) B
  (fun x => (L0 x,M0 x)) _ _ aa (dl _ (ba _ aa)) (dm _ aa) zero one two).
Qed.
End GluedJetSubstitution.
