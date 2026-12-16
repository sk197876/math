(** Kolasiński, Theorem 10.8. Linear chart projections preserve
    class (k,alpha). Use the coordinate partials of Federer
    5.2.15(8) and the ordinary chain rule. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  Hom TensorUP Bilinear HilbertFormCompactness FiniteCoordinates EuclideanCoordinateTopology RealNormUP ScalarInnerProduct
  NormDifferentialUP NormDifferentialLocal NormDifferentialLinear NormDifferentialChain NormOpenDomainLaws
  NormRegularity NormRegularityLinearMaps RegularityStatement RegularityHolderCalculus
  RegularityJetRecursion RegularityJetPartials RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolderLinearPrecomposition.
Variables (R : realType) (m n l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Variables (p : Hom (E n) (E m)) (alpha : R).
Local Notation HC d f j := (@is_holder_jet_class R d (E l) (@euclidean_inner_product R l) (IP l) setT f j alpha).

Theorem mk2_10_8_holder_precompose_linear :
  0 < alpha -> alpha <= 1 -> norm_bounded_linear (N n) (N m) p ->
  forall k (g : E m -> E l), HC m g k -> HC n (fun x => g (p x)) k.
Proof.
move=> alpha0 alpha1 bounded_p.
have full d : forall x : E d, True -> norm_domain_interior (N d) setT x.
  move=> x _; exact: norm_full_domain_interior.
have [M [M0 bound]] := bounded_p.
pose T := M+1.
have T0 : 0 < T by rewrite /T addrC ltr_wpDr.
have bound_T x : N m (p x)<=T*N n x.
  apply: le_trans (bound x) _.
  have M_T : M<=T by rewrite /T; lra.
  exact: (@ler_wpM2r R (N n x) (inner_norm_nonnegative (IP n) x) _ _ M_T).
elim=> [|k induction] g holder.
- move: holder=> /(@regularity_holder_jet_zero_near R m (E l) _ (IP l) setT g alpha (full m) alpha0)
    [regular local].
  apply/(@regularity_holder_jet_zero_near R n (E l) _ (IP l) setT (fun x => g (p x)) alpha (full n) alpha0).
  split.
    exact: (@norm_class_precompose_linear R (E n) (E m) (E l) (N n) (N m) (N l) (hN n) (hN m) (hN l)
      setT g p 0 bounded_p regular).
  move=> a _.
  have [r [C [r0 [C0 [_ cap]]]]] := local (p a) I.
  exists (r/T),(C*real_power T alpha); split; first by rewrite divr_gt0.
  split; first exact: mulr_ge0 C0 (real_power_nonnegative _ _).
  split; first by move=> x _.
  move=> x y xa ya.
  have near z : N n (z-a) < r/T -> N m (p z-p a) < r.
    move=> small; rewrite -(linB (hom_linear p)).
    apply: le_lt_trans (bound_T (z-a)) _.
    by move: small; rewrite ltr_pdivlMr // mulrC.
  apply: le_trans (cap _ _ (near x xa) (near y ya)) _.
  rewrite -(linB (hom_linear p)) -mulrA -(real_power_product _ (ltW T0) (inner_norm_nonnegative _ _)).
  apply: (@ler_wpM2l R C C0).
  exact: (real_power_monotone (inner_norm_nonnegative _ _) (bound_T (x-y)) alpha0).
move: holder=> /regularity_holder_jet_class_succ [g1 derivatives].
apply/regularity_holder_jet_class_succ; split.
  exact: (@norm_class_precompose_linear R (E n) (E m) (E l) (N n) (N m) (N l) (hN n) (hN m) (hN l)
    setT g p 1 bounded_p g1).
move=> i.
pose c := p (@coordinate_basis R n i).
pose h j x := (c j)*:(@regularity_partial R m (E l) _ (IP l) setT g [:: j] (p x)).
have h_holder j : HC n (h j) k.
  apply: (@regularity_holder_class_scalar R n (E l) _ (IP l) setT
    (fun _ : E n => (c j : R^o)) (fun x => @regularity_partial R m (E l) _ (IP l) setT g [:: j] (p x))
    k alpha (full n) alpha0 alpha1).
  - exact: (@regularity_holder_class_constant R n R^o _ (@scalar_inner_productP R) setT (c j) k alpha
      (full n) alpha0 alpha1).
  exact: induction _ (derivatives j).
have sum_holder : HC n (fun x => \sum_(j : 'I_m) h j x) k.
  have sum_eq : (fun x => \sum_(j : 'I_m) h j x) = (fun x => \sum_(j <- enum 'I_m) h j x).
    by apply: funext=> x; rewrite big_enum.
  rewrite sum_eq.
  exact: (@regularity_holder_class_sum R n (E l) _ (IP l) ('I_m) (enum 'I_m) setT h k alpha
    (full n) alpha0 alpha1 h_holder).
apply: (@regularity_holder_class_agree R n (E l) _ (IP l) setT _ _ k alpha (full n) alpha0 _ sum_holder).
move=> x _.
have [D [actual derivative]] := @regularity_partial_first_class R m (E l) _ (IP l) setT g 1 (p x) (leqnn 1) g1 I.
have linear_actual := @norm_differential_linear R (E n) (E m) (N n) (N m) (hN n) (hN m) setT x p
  (full n x I) bounded_p.
have composition := @norm_differential_chain R (E n) (E m) (E l) (N n) (N m) (N l)
  (hN n) (hN m) (hN l) setT setT p g x p D linear_actual actual.
have composition_full := @norm_differential_restrict R (E n) (E l) (N n) (N l)
  (fun z => True /\ True) setT (fun z => g (p z)) x (hom_comp D p)
  (fun _ _ => conj I I) (full n x I) composition.
rewrite (regularity_partial_first i composition_full) hom_compE -/c.
rewrite -{1}(euclidean_coordinate_expansion c) linear_sum.
apply: eq_bigr=> j _.
by rewrite /h derivative linearZ.
Qed.

End HolderLinearPrecomposition.
