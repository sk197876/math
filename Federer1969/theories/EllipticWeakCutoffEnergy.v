(** Federer (1969), 5.2.3, p. 536: in the weak equation,
    the terms containing the zeroth-order coefficient cancel
    between the tests phi f and phi² f. The remaining energy
    is that of the derivative falling on the cutoff. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear InnerProductUP
  GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts InnerMetric
  CurrentMapDifferential SymmetricForms
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  PartialFunctionUP PartialFunctionBasic PartialFunctionPair PartialFunctionBinaryOperation
  SummableRealFunctionUP SummableRealArithmetic RealSubsetIntegralGraph TotalScalarCutoff
  EllipticL2 EllipticSystemForms EllipticWeakSystems EllipticCutoffIdentity EllipticPairingGraphs.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section WeakCutoffEnergy.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation J := (@euclidean_inner_product R k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation T := (inner_metric_space (@euclidean_inner_productP R m)).
Variable U : set X.
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation S := [set x : T | U x].
Local Notation nu := (measure_restrict mu S).
Local Notation D := (@current_map_differential R m k U).
Variable A : X -> S_m H R^o 2.
Variable lambda c : R.
Variables (Omega : partial_function T H) (chi : partial_function T Y).
Variable f : X -> Y.
Variable phi : X -> R.
Variable P : X -> H.
Local Notation F := (fun x => phi x *: f x).
Local Notation G := (fun x => phi x ^+ 2 *: f x).

(** Source for [elliptic_weak_cutoff_energy]: the first
    three lines of the cutoff calculation on p. 536 of
    Federer 5.2.3, after the tests are admitted by the weak
    equation and shifted coercivity. *)
Theorem elliptic_weak_cutoff_energy
    (bF aF s bG aG u v : R) :
  is_elliptic_energy U A (D F) (D F) bF ->
  elliptic_l2_pairing nu J (partial_function_total F)
    (partial_function_total F) aF%:E ->
  is_elliptic_gradient_square U (D F) s ->
  c * s <= bF + lambda * aF ->
  is_elliptic_energy U A (D f) (D G) bG ->
  elliptic_l2_pairing nu J (partial_function_total f)
    (partial_function_total G) aG%:E ->
  elliptic_l2_pairing nu Q Omega (partial_function_total (D G)) u%:E ->
  elliptic_l2_pairing nu J chi (partial_function_total G) v%:E ->
  bG + lambda * aG = u + v ->
  (forall x, U x -> D F x = P x + phi x *: D f x /\
    D G x = (2 * phi x) *: P x + phi x ^+ 2 *: D f x) ->
  exists q : R, is_elliptic_energy U A P P q /\ c * s <= q + u + v.
Proof.
move=> hBF hAF hs hLe hBG hAG hu hv hEq hD.
pose hm := euclidean_lebesgue_is_measure R m.
have hFF := (@elliptic_total_pairing_integral_iff R T Y J nu F F aF%:E).1 hAF.
have hFG := (@elliptic_total_pairing_integral_iff R T Y J nu f G aG%:E).1 hAG.
have hSame : (fun x : T => J (F x) (F x)) = (fun x : T => J (f x) (G x)).
  apply: funext=> x.
  rewrite (bilZl (inner_bilinear (@euclidean_inner_productP R k)))
    !(bilZr (inner_bilinear (@euclidean_inner_productP R k))).
  change (phi x * (phi x * J (f x) (f x)) = phi x ^+ 2 * J (f x) (f x)).
  ring.
rewrite hSame in hFF.
have hVals := EFin_inj (measure_integral_unique hFF hFG).
have hCut j q :
    is_measure_subset_integral mu S (real_total_integrand j) q%:E ->
    is_measure_integral mu (real_total_integrand (total_scalar_cutoff S j)) q%:E.
  exact: (@real_subset_integral_total R T mu S j (total_scalar_cutoff S j)
    q%:E (fun x hx => total_scalar_cutoff_on j hx) (fun x hx => total_scalar_cutoff_off j hx)).1.
pose BF x := elliptic_form_value (A x) (D F x) (D F x).
pose BG x := elliptic_form_value (A x) (D f x) (D G x).
pose BP x := elliptic_form_value (A x) (P x) (P x).
have hIF := @hCut BF bF hBF.
have hIG := @hCut BG bG hBG.
have hI := real_total_integral_subtract hm hIF hIG.
have hId : (fun x => total_scalar_cutoff S BF x - total_scalar_cutoff S BG x) =
    total_scalar_cutoff S BP.
  apply: funext=> x; case: (pselect (S x))=> hx.
  - rewrite !total_scalar_cutoff_on //.
    have [hdF hdG] := hD x hx.
    by rewrite /BF /BG /BP hdF hdG elliptic_cutoff_energy_identity addrK.
  - by rewrite !total_scalar_cutoff_off // subrr.
rewrite hId in hI.
exists (bF-bG); split.
- exact: (@real_subset_integral_total R T mu S BP (total_scalar_cutoff S BP)
    (bF-bG)%:E (fun x hx => total_scalar_cutoff_on BP hx)
    (fun x hx => total_scalar_cutoff_off BP hx)).2 hI.
by rewrite hVals in hLe; lra.
Qed.
End WeakCutoffEnergy.
