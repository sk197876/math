(** Federer (1969), 4.1.28, p. 386:
    absolutely summable integer terms on one
    actual tangent line have an integer limit.
    In positive degree the signed limit is
    simple; a zero limit is removed only
    in the later cancellation carrier. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading ExteriorNorm AssociatedSubspace
  FiniteExteriorPowers SimpleElementary SimpleProportionality
  CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm
  CurrentSimpleIntegerCommonLine NormedIntegerLinePointwiseLimit
  RealIntegerNumericalSum NonnegativeSum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_integer_tangent_line_limit]: the common
    tangent and integer length survive the actual
    pointwise limit in 4.1.28, p. 386.
    No infinite vector sum or pointwise equality
    outside its proved convergence domain is introduced. *)
Theorem current_integer_tangent_line_limit (R : realType) (h2 : (1+1:R)!=0) n m
    (u : nat -> exterior_power (R_n R n) m) (P : set (R_n R n))
    (eta : real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)) :
  (0<m)%N ->
  (forall i, u i!=0 -> simple (u i) /\
    (exists q : nat, exterior_norm h2 (@euclidean_inner_productP R n) (u i)=q%:R) /\
    [set z | FedererSimple.T (u i) z]= P) ->
  (nonnegative_sum setT (fun i => (@current_vector_mass R h2 n m (u i))%:E)< +oo)%E ->
  (fun k => (\sum_(i<k) u i : real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)))
    @ \oo --> eta ->
  simple eta /\ (eta!=0 -> exists q : nat, (0<q)%N /\
    exterior_norm h2 (@euclidean_inner_productP R n) eta=q%:R /\
    [set z | FedererSimple.T eta z]= P).
Proof.
move=> hM hTerms hFinite hLimit.
pose X := R_n R n.
pose V := exterior_power X m.
pose N := @current_vector_mass R h2 n m.
pose hN := @current_vector_mass_real_norm R h2 n m.
pose M := real_norm_metric_space hN.
have hZeroSimple : simple (0 : V).
  have h := @simple_scale R X m
    (e_lambda (fun _ : 'I_m => (0 : X)) (ord_tuple m)) 0%R hM
    (@product_simple R X m (fun _ : 'I_m => 0%R)).
  by rewrite scale0r in h.
case: (eqVneq eta 0)=> [hZero|hNonzero].
- split; first by rewrite hZero.
  by move=> h; exfalso; move: h; rewrite ?hZero ?eqxx.
- have [j hJ] : exists j, u j!=0.
    case: (pselect (exists j, u j!=0))=> hSome; first exact: hSome.
    have hAll i : u i=0.
      case: (eqVneq (u i) 0)=> [hZero|hNot]; first exact: hZero.
      exact: False_ind _ (hSome (ex_intro _ i hNot)).
    pose S := fun k => \sum_(i<k) u i.
    have hPrefixes k : S k=0 by apply: big1=> i _; exact: hAll.
    have hEventual : \forall k \near \oo, [set (0 : M)] (S k).
      exists 0%N=> // k _; exact: hPrefixes.
    have hClosed : @closed M [set (0 : M)] :=
      compact_closed (@metric_hausdorff R M) (@compact_set1 M (0 : M)).
    have hProper : ProperFilter (\oo : set_system nat) by typeclasses eauto.
    have hEtaZero : eta=0 := @closed_cvg nat M \oo hProper S [set (0 : M)]
      hClosed hEventual eta hLimit.
    by move: hNonzero; rewrite hEtaZero eqxx.
  have [tau [a [hSimpleTau [hUnit [hLine hInteger]]]]] :=
    @current_simple_integer_common_line R h2 n m u P j hJ hTerms.
  have [b [hB [hValue hMass]]] := @normed_integer_line_pointwise_limit R V N hN
    tau u a eta hUnit hLine hInteger hFinite hLimit.
  have hBNonzero : b!=0.
    apply/eqP=> hBZero; move: hNonzero; by rewrite hValue hBZero scale0r eqxx.
  have [q [hQ hAbsolute]] := real_integer_nonzero_absolute_nat hB hBNonzero.
  have hSimple : simple eta.
    rewrite hValue; exact: (@simple_scale R X m tau b hM hSimpleTau).
  have hTauNonzero : tau!=0.
    apply/eqP=> hTauZero.
    have hZeroNorm : N tau = 0 by rewrite hTauZero; exact: real_seminorm_zero hN.1.
    have hFalse : (1:R) = 0 := eq_trans (esym hUnit) hZeroNorm.
    by move: (oner_neq0 R); rewrite hFalse eqxx.
  have hANonzero : a j!=0.
    apply/eqP=> hAZero; move: hJ; by rewrite (hLine j) hAZero scale0r eqxx.
  have hSameJ := (@simple_associated_equal R h2 X m (u j) tau
    hJ hTauNonzero hSimpleTau).2 (ex_intro _ (a j) (conj hANonzero (hLine j))).
  have hTauPlane : [set z | FedererSimple.T tau z]= P.
    rewrite -(hTerms j hJ).2.2; apply: funext=> z; apply: propext.
    exact: iff_sym (hSameJ z).
  have hSameEta := (@simple_associated_equal R h2 X m eta tau
    hNonzero hTauNonzero hSimpleTau).2 (ex_intro _ b (conj hBNonzero hValue)).
  have hPlane : [set z | FedererSimple.T eta z]= P.
    rewrite -hTauPlane; apply: funext=> z; apply: propext; exact: hSameEta z.
  split; first exact: hSimple.
  move=> _; exists q; split; first exact: hQ.
  split; last exact: hPlane.
  rewrite -(@current_simple_vector_euclidean_norm R h2 n m eta (fun _ => hSimple)).
  exact (eq_trans hMass hAbsolute).
Qed.
