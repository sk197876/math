(** Federer (1969), 5.2.3, p. 535: the frozen-energy and
    squared-gradient kernels in the two Fubini integrals. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology
  num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanRankOneInner EuclideanRankOneOperatorPairing
  CoordinateProjection InnerCoordinateContinuity OrthonormalFamilies
  InnerProductUP InnerNorm InnerMetric InnerOwnNormTopology HomeomorphismUP
  NormMetric NormMetricContinuity RealMetricBackground FiniteInnerPairingMeasurable
  RealLineSeparability SeparableMetricBaseSealed TopologicalProductMaps BorelProductMaps
  BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct
  SymmetricForms EuclideanLebesgueDimensions ProductMeasure CountablyMeasurableUP CountablyMeasurableFunctions
  ExtendedRealOrderTopology SummableRealFunctionUP EllipticSystemForms
  EllipticCoordinateEnergy EllipticProductMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory
  numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_borel_scalar_sum]: sums in the
    finite coefficient expansion of the integrand,
    Federer 5.2.3, pp. 535 and 537. *)
Local Lemma elliptic_borel_scalar_sum (R : realType) (X : topologicalType)
    (f g : X -> real_line_metric R) :
  is_borel_function f -> is_borel_function g ->
  is_borel_function (fun x => (f x + g x : real_line_metric R)).
Proof.
move=> hf hg.
have [D [hCount hDense]] := @real_line_countable_dense R.
pose B := @SeparableMetricBase.value R [the metricType R of real_line_metric R] D hCount hDense.
have hB := @SeparableMetricBase.laws R [the metricType R of real_line_metric R] D hCount hDense.
have hPair := @borel_pair_function X [the topologicalType of real_line_metric R]
  [the topologicalType of real_line_metric R] f g B B hB hB hf hg.
have hAdd : continuous (fun p : real_line_metric R * real_line_metric R =>
    (p.1 + p.2 : real_line_metric R)).
  change (continuous (fun p : R^o * R^o => p.1 + p.2)).
  exact: add_continuous.
exact: borel_function_composition hPair (continuous_borel_function hAdd).
Qed.

(** Source for [elliptic_borel_finite_scalar_sum]: the finite
    matrix expansion in Federer 5.2.3, p. 537, preserves
    Borel measurability in the frozen integral on p. 535. *)
Lemma elliptic_borel_finite_scalar_sum (R : realType) (X : topologicalType)
    (J : finType) (f : J -> X -> real_line_metric R) :
  (forall j, is_borel_function (f j)) ->
  is_borel_function (fun x => (\sum_(j : J) f j x : real_line_metric R)).
Proof.
move=> hF.
have hSeq (s : seq J) :
    is_borel_function (fun x => (\sum_(j <- s) f j x : real_line_metric R)).
  elim: s=> [|i s ih].
  - have hE : (fun x => (\sum_(j <- [::]) f j x : real_line_metric R)) =
      (fun _ => (0 : real_line_metric R)) by apply: funext=> x; rewrite big_nil.
    rewrite hE; apply: continuous_borel_function=> x; exact: cvg_cst.
  have hE : (fun x => (\sum_(j <- i :: s) f j x : real_line_metric R)) =
      (fun x => (f i x + \sum_(j <- s) f j x : real_line_metric R))
    by apply: funext=> x; rewrite big_cons.
  rewrite hE; exact: elliptic_borel_scalar_sum (hF i) ih.
have hE : (fun x => (\sum_(j : J) f j x : real_line_metric R)) =
    (fun x => (\sum_(j <- enum J) f j x : real_line_metric R))
  by apply: funext=> x; rewrite big_enum.
rewrite hE; exact: hSeq.
Qed.

(** Source for [elliptic_hom_entry_continuous]: continuity
    of the standard Hom coordinates used in the coefficient
    expansion of Federer 5.2.3, pp. 535 and 537. *)
Lemma elliptic_hom_entry_continuous (R : realType) m k (i : 'I_m) (j : 'I_k) :
  let h := @euclidean_hom_inner_productP R m k in
  continuous (fun u : inner_metric_space h => (u (@coordinate_basis R m i) j : real_line_metric R)).
Proof.
move=> h.
pose H := Hom (R_n R m) (R_n R k).
pose W := inner_metric_space h.
pose S := [the topologicalType of (W*W)%type].
pose P := @euclidean_hom_inner_product R m k.
pose e := euclidean_rank_one_hom (@coordinate_basis R m i) (@coordinate_basis R k j).
have hEval (u : W) : P e u = u (@coordinate_basis R m i) j.
  by rewrite /P /e euclidean_rank_one_operator_pairing euclidean_inner_symmetric euclidean_inner_basis.
have hChange : (fun u : W => (u (@coordinate_basis R m i) j : real_line_metric R)) =
    (fun u : W => (P e u : real_line_metric R)) by apply: funext=> x; rewrite hEval.
rewrite hChange.
have hConst : continuous (fun _ : W => (e : W)).
  exact (@cst_continuous W W (e : W)).
have hId : continuous (fun u : W => u) by move=> u; exact: cvg_id.
have hPair := @topological_pair_continuous W W W (fun _=>e) (fun u=>u) hConst hId.
have hPairing := @inner_pairing_joint_continuous R H P h.
move=> u; exact (@continuous_comp W S (real_line_metric R) (fun y=>(e,y))
  (fun y=>(P y.1 y.2 : real_line_metric R)) u (hPair u) (hPairing (e,u))).
Qed.

Section FrozenProductMeasurable.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation V := (Hom X Y).
Local Notation J := ('I_m * 'I_k)%type.
Local Notation T := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation hQ := (@euclidean_hom_inner_productP R m k).
Local Notation W := (inner_metric_space hQ).
Local Notation M := (real_line_metric R).
Local Notation N := (inner_norm hQ).
Local Notation P := [the topologicalType of (T * T)%type].
Local Notation e := (fun j : J => euclidean_rank_one_hom
  (@coordinate_basis R m j.1) (@coordinate_basis R k j.2)).
Local Notation entry := (fun (v : V) (j : J) => v (@coordinate_basis R m j.1) j.2).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation nu := (product_measure hm hm).
Variable A : X -> S_m V R^o 2.
Variable eta : X -> V.
Variable phi : X -> X -> R.
Hypothesis hEta : continuous (fun x : T => (eta x : W)).
Hypothesis hPhi : is_borel_function (fun p : P => (phi p.1 p.2 : M)).
Hypothesis hA : forall v w, is_borel_function (fun b : T => (elliptic_form_value (A b) v w : M)).
Local Notation ph := (fun p : P => (phi p.1 p.2 : M)).
Local Notation hpow := (fun p : P => (phi p.1 p.2 ^+ 2 : M)).

(** Source for [elliptic_frozen_product_countably_measurable]:
    the frozen energy in the double integral on p. 535 of
    Federer 5.2.3. The finite coefficient expansion is the
    same matrix expansion used on p. 537. *)
Theorem elliptic_frozen_product_countably_measurable :
  is_countably_measure_measurable_function nu (0%E : extended_real_line R)
    (real_total_integrand (fun p : P => phi p.1 p.2 ^+ 2 *
      elliptic_form_value (A p.1) (eta p.2) (eta p.2))).
Proof.
apply: elliptic_borel_product_integrand.
have hPhiSq : is_borel_function hpow.
  have hEq : hpow = (fun p => (ph p * ph p : M)) by apply: funext=> p; rewrite expr2.
  rewrite hEq; exact: borel_finite_real_product hPhi hPhi.
apply: borel_finite_real_product; first exact: hPhiSq.
have hEntry (j : J) : continuous (fun x : T => (entry (eta x) j : M)).
  move=> x; exact (@continuous_comp T W M (fun y=>(eta y:W))
    (fun u=>(entry u j:M)) x (@hEta x)
    (@elliptic_hom_entry_continuous R m k j.1 j.2 (eta x))).
have hEtaB j : is_borel_function (fun p : P => (entry (eta p.2) j : M)).
  apply: continuous_borel_function=> p.
  exact: continuous_comp (@second_projection_continuous T T p) (hEntry j p.2).
have hAij (i j : J) : is_borel_function (fun p : P => (elliptic_form_value (A p.1) (e i) (e j) : M)).
  exact: borel_function_composition (continuous_borel_function (@first_projection_continuous T T))
    (hA (e i) (e j)).
have hEq : (fun p : P => (elliptic_form_value (A p.1) (eta p.2) (eta p.2) : M)) =
  (fun p : P => (\sum_(i : J) \sum_(j : J)
    entry (eta p.2) i * entry (eta p.2) j * elliptic_form_value (A p.1) (e i) (e j) : M))
  by apply: funext=> p; rewrite elliptic_coordinate_energy.
rewrite hEq.
apply: elliptic_borel_finite_scalar_sum=> i.
apply: elliptic_borel_finite_scalar_sum=> j.
apply: borel_finite_real_product; last exact: hAij.
exact: borel_finite_real_product (hEtaB i) (hEtaB j).
Qed.

(** Source for [elliptic_weighted_gradient_countably_measurable]:
    the squared-gradient kernel in the other original
    Fubini integral, Federer 5.2.3, p. 535. *)
Theorem elliptic_weighted_gradient_countably_measurable :
  is_countably_measure_measurable_function nu (0%E : extended_real_line R)
    (real_total_integrand (fun p : P => phi p.1 p.2 ^+ 2 * N (eta p.2) ^+ 2)).
Proof.
apply: elliptic_borel_product_integrand.
have hNH : continuous (fun x : W => (N x : M)).
  move=> x.
  apply: continuous_comp (@homeomorphism_continuous _ _ _ _ (inner_own_norm_homeomorphism hQ) x) _.
  exact: real_norm_metric_norm_continuous.
have hB : is_borel_function (fun p : P => (N (eta p.2) : M)).
  apply: continuous_borel_function=> p.
  exact: continuous_comp (@second_projection_continuous T T p)
    (continuous_comp (@hEta p.2) (hNH (eta p.2))).
have hEq : (fun p : P => (phi p.1 p.2 ^+ 2 * N (eta p.2) ^+ 2 : M)) =
    (fun p : P => ((ph p * ph p) * (N (eta p.2) * N (eta p.2)) : M))
  by apply: funext=> p; rewrite !expr2.
rewrite hEq; exact: borel_finite_real_product
  (borel_finite_real_product hPhi hPhi) (borel_finite_real_product hB hB).
Qed.
End FrozenProductMeasurable.
