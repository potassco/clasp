//
// Copyright (c) 2006-present Benjamin Kaufmann
//
// This file is part of Clasp. See https://potassco.org/clasp/
//
// Permission is hereby granted, free of charge, to any person obtaining a copy
// of this software and associated documentation files (the "Software"), to
// deal in the Software without restriction, including without limitation the
// rights to use, copy, modify, merge, publish, distribute, sublicense, and/or
// sell copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in
// all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
// FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS
// IN THE SOFTWARE.
//
#include <clasp/weight_constraint.h>

#include <clasp/solver.h>

#include <catch2/catch_test_macros.hpp>

#include <algorithm>

using namespace std;

namespace Clasp::Test {
static bool newWeightConstraint(const SharedContext& ctx, Literal con, WeightLitVec& lits, Weight_t bound) {
    return WeightConstraint::create(*ctx.master(), con, lits, bound,
                                    WeightConstraint::create_only_btb | WeightConstraint::create_only_bfb)
        .ok();
}
static uint32_t impLevel(Solver& s, Literal con, WeightLitVec lits, int bound,
                         WeightConstraint::CreateFlag flags = {}) {
    return WeightConstraint::implicationLevel(s, con, lits, bound, flags);
}
static bool checkImpLevel(Solver& s, const LitVec& lits, int bound, WeightConstraint::CreateFlag flags,
                          uint32_t expected) {
    WeightLitVec wlits;
    for (auto lit : drop(lits, 1u)) { wlits.push_back({lit, 1}); }
    return WeightConstraint::implicationLevel(s, lits[0], wlits, bound, flags) == expected;
}
static bool checkImpLevel(Solver& s, const LitVec& lits, int bound, WeightConstraint::CreateFlag flags = {}) {
    return checkImpLevel(s, lits, bound, flags, s.decisionLevel());
}
static bool checkImpLevel(Solver& s, const LitVec& lits, int bound, LitVec& assume) {
    ranges::sort(assume);
    do {
        for (auto i : assume) {
            REQUIRE(s.assume(i));
            REQUIRE(s.propagate());
        }
        if (not checkImpLevel(s, lits, bound)) {
            return false;
        }
        s.undoUntil(0);
    } while (ranges::next_permutation(assume).found);
    return true;
}
static bool checkImpLevel(Solver& s, Literal con, const WeightLitVec& lits, int bound, LitVec& assume) {
    ranges::sort(assume);
    do {
        for (auto i : assume) {
            REQUIRE(s.assume(i));
            REQUIRE(s.propagate());
        }
        if (impLevel(s, con, lits, bound, {}) != s.decisionLevel()) {
            return false;
        }
        s.undoUntil(0);
    } while (ranges::next_permutation(assume).found);
    return true;
}
static bool newCardinalityConstraint(const SharedContext& ctx, const LitVec& lits, int bound) {
    REQUIRE(lits.size() > 1);
    WeightLitVec wlits;
    for (auto lit : drop(lits, 1u)) { wlits.push_back({lit, 1}); }
    return newWeightConstraint(ctx, lits[0], wlits, bound);
}
static bool checkPropagate(Solver& solver, LitVec& assume, const LitVec& expect) {
    ranges::sort(assume);
    do {
        for (auto i : assume) {
            REQUIRE(solver.assume(i));
            REQUIRE(solver.propagate());
        }
        for (auto i : expect) {
            REQUIRE(solver.isTrue(i));
            LitVec reason;
            solver.reason(i, reason);
            REQUIRE(assume.size() == reason.size());
            for (auto j : assume) { REQUIRE(contains(reason, j)); }
        }
        solver.undoUntil(0);
    } while (ranges::next_permutation(assume).found);
    return true;
}
TEST_CASE("Cardinality constraints", "[constraint][pb][asp]") {
    SharedContext ctx;
    auto&         solver = *ctx.master();
    auto          body   = posLit(ctx.addVar(VarType::body));
    auto          a      = posLit(ctx.addVar(VarType::atom));
    auto          b      = posLit(ctx.addVar(VarType::atom));
    auto          c      = posLit(ctx.addVar(VarType::atom));
    auto          d      = posLit(ctx.addVar(VarType::atom));
    auto          e      = posLit(ctx.addVar(VarType::atom));
    ctx.startAddConstraints(10);
    LitVec lits;
    lits.push_back(body);
    lits.push_back(a);
    lits.push_back(~b);
    lits.push_back(~c);
    lits.push_back(d);
    SECTION("testAssertTriviallySat") {
        lits.resize(2);
        REQUIRE(checkImpLevel(solver, lits, 0));
        REQUIRE(checkImpLevel(solver, lits, 0, WeightConstraint::create_only_btb | WeightConstraint::create_only_bfb));
        REQUIRE(checkImpLevel(solver, lits, 0, WeightConstraint::create_only_bfb));
        lits[0] = lit_true;
        REQUIRE(checkImpLevel(solver, lits, 0, {}, UINT32_MAX));
        lits[0] = body;
        REQUIRE(checkImpLevel(solver, lits, 0, WeightConstraint::create_only_btb, UINT32_MAX));
        REQUIRE(newCardinalityConstraint(ctx, lits, 0));
        REQUIRE(solver.isTrue(body));
        REQUIRE(ctx.numConstraints() == 0);
    }
    SECTION("testAssertTriviallyUnSat") {
        REQUIRE(checkImpLevel(solver, lits, 5));
        REQUIRE(checkImpLevel(solver, lits, 5, WeightConstraint::create_only_btb));
        lits[0] = lit_false;
        REQUIRE(checkImpLevel(solver, lits, 5, {}, UINT32_MAX));
        lits[0] = body;
        REQUIRE(checkImpLevel(solver, lits, 5, WeightConstraint::create_only_bfb, UINT32_MAX));
        REQUIRE(newCardinalityConstraint(ctx, lits, 5));
        REQUIRE(solver.isFalse(body));
        REQUIRE(ctx.numConstraints() == 0);
    }
    SECTION("testAssertNotSoTriviallySat") {
        solver.force(lits[1], nullptr);
        solver.force(lits[2], nullptr);
        REQUIRE(checkImpLevel(solver, lits, 2));
        REQUIRE(newCardinalityConstraint(ctx, lits, 2));
        REQUIRE(solver.isTrue(body));
        REQUIRE(ctx.numConstraints() == 0);
    }
    SECTION("testAssertNotSoTriviallyUnSat") {
        solver.force(~lits[1], nullptr);
        solver.force(~lits[3], nullptr);
        REQUIRE(checkImpLevel(solver, lits, 3));
        REQUIRE(newCardinalityConstraint(ctx, lits, 3));
        REQUIRE(solver.isTrue(~body));
        REQUIRE(ctx.numConstraints() == 0);
    }
    SECTION("testTrivialBackprop") {
        SECTION("implied") {
            lits[0] = lit_true;
            REQUIRE(checkImpLevel(solver, lits, 4, {}));
        }
        SECTION("not implied") {
            lits[0] = lit_true;
            REQUIRE(checkImpLevel(solver, lits, 4, WeightConstraint::create_only_bfb, UINT32_MAX));
        }
    }
    SECTION("testTrivialBackpropFalse") {
        solver.force(~body, nullptr);
        REQUIRE(checkImpLevel(solver, lits, 1));
        REQUIRE(checkImpLevel(solver, lits, 1, WeightConstraint::create_only_btb, UINT32_MAX));
        REQUIRE(newCardinalityConstraint(ctx, lits, 1));
        REQUIRE(ctx.numConstraints() == 0);
        REQUIRE(solver.isFalse(lits[1]));
        REQUIRE(solver.isFalse(lits[2]));
        REQUIRE(solver.isFalse(lits[3]));
        REQUIRE(solver.isFalse(lits[4]));
    }
    SECTION("testIntegrateNewVars") {
        lits.resize(3);
        auto f = posLit(ctx.addVar(VarType::atom));
        REQUIRE_FALSE(ctx.master()->validVar(f.var()));
        SECTION("body") { lits[0] = f; }
        SECTION("other") { lits[2] = f; }
        REQUIRE(newCardinalityConstraint(ctx, lits, 1));
        REQUIRE(ctx.master()->validVar(f.var()));
    }

    SECTION("test propagate") {
        LitVec      assume, expect;
        std::string test;
        SECTION("forwardTrue") {
            assume.push_back(a);
            assume.push_back(~c);
            expect.push_back(body);
            test = "forwardTrue";
        }
        SECTION("forwardFalse") {
            assume.push_back(~a);
            assume.push_back(c);
            assume.push_back(~d);
            expect.push_back(~body);
            test = "forwardFalse";
        }
        SECTION("backwardTrue") {
            assume.push_back(body);
            assume.push_back(c);
            assume.push_back(~d);
            expect.push_back(a);
            expect.push_back(~b);
            test = "backwardTrue";
        }
        SECTION("backwardFalse") {
            assume.push_back(~body);
            assume.push_back(d);
            expect.push_back(~a);
            expect.push_back(b);
            expect.push_back(c);
            test = "backwardFalse";
        }
        INFO(test);
        REQUIRE(checkImpLevel(solver, lits, 2, assume));
        REQUIRE(newCardinalityConstraint(ctx, lits, 2));
        REQUIRE(checkPropagate(solver, assume, expect));
    }
    SECTION("test propagate conflict") {
        LitVec  assume;
        Literal cflLit;
        SECTION("forwardTrueConflict") {
            assume.push_back(a);
            assume.push_back(~c);
            cflLit = ~body;
        }
        SECTION("forwardFalseConflict") {
            assume.push_back(~a);
            assume.push_back(c);
            assume.push_back(~d);
            cflLit = body;
        }
        SECTION("backwardTrueConflict") {
            assume.push_back(body);
            assume.push_back(c);
            assume.push_back(~d);
            cflLit = b;
        }
        SECTION("backwardFalseConflict") {
            assume.push_back(~body);
            assume.push_back(d);
            cflLit = ~b;
        }
        REQUIRE(checkImpLevel(solver, lits, 2, assume));
        REQUIRE(newCardinalityConstraint(ctx, lits, 2));
        do {
            for (auto i : irange(size32(assume) - 1)) {
                REQUIRE(solver.assume(assume[i]));
                REQUIRE(solver.propagate());
            }
            REQUIRE(solver.assume(assume.back()));
            REQUIRE(solver.force(cflLit, nullptr));
            REQUIRE_FALSE(solver.propagate());
            const auto& cfl = solver.conflict();
            REQUIRE(assume.size() + 1 == cfl.size());
            for (auto i : assume) { REQUIRE(contains(cfl, i)); }
            REQUIRE(contains(cfl, cflLit));
            solver.undoUntil(0);
        } while (ranges::next_permutation(assume).found);
    }
    SECTION("testReasonBug") {
        lits.push_back(~e);
        REQUIRE(newCardinalityConstraint(ctx, lits, 3));
        LitVec assume, reason;
        assume.push_back(a);
        assume.push_back(~b);
        assume.push_back(~d);
        assume.push_back(e);
        for (auto i : assume) {
            REQUIRE(solver.assume(i));
            REQUIRE(solver.propagate());
        }
        REQUIRE(assume.size() == solver.numAssignedVars());

        // B -> ~c because of: ~d, e, B
        REQUIRE(solver.assume(body));
        REQUIRE(checkImpLevel(solver, lits, 3));
        REQUIRE(solver.propagate());
        REQUIRE(solver.isTrue(~c));
        // REQUIRE(con == solver.reason(c.var()).constraint());
        solver.reason(~c, reason);
        REQUIRE(LitVec::size_type(3) == reason.size());
        REQUIRE(contains(reason, ~d));
        REQUIRE(contains(reason, e));
        REQUIRE(contains(reason, body));
        solver.undoUntil(solver.decisionLevel() - 1);
        reason.clear();

        // ~B -> c because of: a, ~b, ~B
        REQUIRE(solver.assume(~body));
        REQUIRE(checkImpLevel(solver, lits, 3));
        REQUIRE(solver.propagate());
        REQUIRE(solver.isTrue(c));
        // REQUIRE(con == solver.reason(c.var()).constraint());
        solver.reason(c, reason);
        REQUIRE(LitVec::size_type(3) == reason.size());
        REQUIRE(contains(reason, a));
        REQUIRE(contains(reason, ~b));
        REQUIRE(contains(reason, ~body));
        solver.undoUntil(solver.decisionLevel() - 1);
        reason.clear();

        // ~c -> B because of: a, ~b, ~c
        REQUIRE(solver.assume(~c));
        REQUIRE(checkImpLevel(solver, lits, 3));
        REQUIRE(solver.propagate());
        REQUIRE(solver.isTrue(body));
        // REQUIRE(con == solver.reason(body.var()).constraint());
        solver.reason(body, reason);
        REQUIRE(LitVec::size_type(3) == reason.size());
        REQUIRE(contains(reason, a));
        REQUIRE(contains(reason, ~b));
        REQUIRE(contains(reason, ~c));
        solver.undoUntil(solver.decisionLevel() - 1);

        // c -> ~B because of: ~d, e, c
        REQUIRE(solver.assume(c));
        REQUIRE(checkImpLevel(solver, lits, 3));
        REQUIRE(solver.propagate());
        REQUIRE(solver.isTrue(~body));
        // REQUIRE(con == solver.reason(body.var()).constraint());
        solver.reason(~body, reason);
        REQUIRE(LitVec::size_type(3) == reason.size());
        REQUIRE(contains(reason, ~d));
        REQUIRE(contains(reason, e));
        REQUIRE(contains(reason, c));
        solver.undoUntil(solver.decisionLevel() - 1);
        reason.clear();
    }
    SECTION("testOrderBug") {
        lits.clear();
        lits.push_back(body);
        lits.push_back(a);
        lits.push_back(b);
        REQUIRE(newCardinalityConstraint(ctx, lits, 1));
        solver.assume(e) && solver.propagate();

        solver.force(~a, nullptr);
        solver.force(body, nullptr);
        REQUIRE(checkImpLevel(solver, lits, 1));
        REQUIRE(solver.propagate());
        REQUIRE(solver.isTrue(b));
        LitVec reason;
        solver.reason(b, reason);
        REQUIRE(LitVec::size_type(2) == reason.size());
        REQUIRE(contains(reason, body));
        REQUIRE(contains(reason, ~a));
    }
    SECTION("testBackwardAfterForward") {
        lits.clear();
        lits.push_back(body);
        lits.push_back(a);
        lits.push_back(b);
        REQUIRE(newCardinalityConstraint(ctx, lits, 1));
        solver.assume(a);
        REQUIRE(checkImpLevel(solver, lits, 1));
        REQUIRE(solver.propagate());
        REQUIRE(solver.isTrue(body));
        LitVec reason;
        solver.reason(body, reason);
        REQUIRE(LitVec::size_type(1) == reason.size());
        REQUIRE(contains(reason, a));

        solver.assume(~b);
        REQUIRE(solver.propagate());
        REQUIRE(solver.isTrue(body));
    }
    SECTION("testSimplify") {
        REQUIRE(newCardinalityConstraint(ctx, lits, 2));
        REQUIRE(solver.simplify());
        REQUIRE(1u == ctx.numConstraints());
        solver.force(a, nullptr);
        solver.simplify();
        REQUIRE(1u == ctx.numConstraints());
        solver.force(~c, nullptr);
        solver.simplify();
        REQUIRE(0u == ctx.numConstraints());
    }

    SECTION("testSimplifyCardinality") {
        REQUIRE(newCardinalityConstraint(ctx, lits, 2));
        ctx.addUnary(~a);
        ctx.addUnary(~d);
        ctx.addUnary(~b);
        solver.simplify();
        solver.assume(~c);
        solver.propagate();
        REQUIRE(solver.isTrue(body));
        LitVec out;
        solver.reason(body, out);
        // a, d, and ~b were removed from constraint
        REQUIRE((out.size() == 1 && out[0] == ~c));
    }
    SECTION("testSimplifyWatches") {
        REQUIRE(newCardinalityConstraint(ctx, lits, 2));
        auto nw3 = solver.numWatches(lits[3]) + solver.numWatches(~lits[3]);
        solver.pushRoot(body);
        REQUIRE(nw3 >= solver.numWatches(lits[3]) + solver.numWatches(~lits[3]));
        solver.popRootLevel(1);
        REQUIRE(nw3 == solver.numWatches(lits[3]) + solver.numWatches(~lits[3]));
    }

    SECTION("testImplicationLevel") {
        SECTION("sat") {
            solver.assume(lits[1]) && solver.propagate();
            REQUIRE(checkImpLevel(solver, lits, 1));
            REQUIRE(checkImpLevel(solver, lits, 2, {}, UINT32_MAX));
            SECTION("stronger") {
                solver.assume(lits[0]) && solver.propagate();
                REQUIRE(checkImpLevel(solver, lits, 1, {}, 1));
                REQUIRE(checkImpLevel(solver, lits, 1, WeightConstraint::create_only_btb, UINT32_MAX));
                REQUIRE(checkImpLevel(solver, lits, 1, WeightConstraint::create_only_bfb, 1));
            }
            SECTION("implied") {
                solver.assume(lits[2]) && solver.propagate();
                solver.assume(lits[0]) && solver.propagate();
                REQUIRE(checkImpLevel(solver, lits, 2, {}, 2));
                REQUIRE(checkImpLevel(solver, lits, 2, WeightConstraint::create_only_btb, UINT32_MAX));
                REQUIRE(checkImpLevel(solver, lits, 2, WeightConstraint::create_only_bfb, 2));
            }
        }
        SECTION("unsat") {
            solver.assume(~lits[2]) && solver.propagate();
            solver.assume(~lits[1]) && solver.propagate();
            solver.assume(~lits[3]) && solver.propagate();
            solver.assume(~lits[0]) && solver.propagate();
            SECTION("implied") { REQUIRE(checkImpLevel(solver, lits, 2, {}, 3)); }
            SECTION("ignore") {
                REQUIRE(checkImpLevel(solver, lits, 2, WeightConstraint::create_only_bfb, UINT32_MAX));
            }
        }
    }
    SECTION("removeWatchBug") {
        lits.clear();
        lits.assign({d, ~a, ~b, ~c, d, e});
        REQUIRE(newCardinalityConstraint(ctx, lits, 2));
        lits.assign({e, ~a, ~b, ~c, d, e});
        REQUIRE(newCardinalityConstraint(ctx, lits, 4));
        lits.assign({a, ~a, ~b, ~c, d, e});
        REQUIRE(newCardinalityConstraint(ctx, lits, 3));
        ctx.endInit();
        ctx.master()->force(d);
        REQUIRE(ctx.master()->propagate());
    }
}

TEST_CASE("Weight constraints", "[constraint][pb][asp]") {
    SharedContext ctx;
    auto&         solver = *ctx.master();
    auto          body   = posLit(ctx.addVar(VarType::body));
    auto          a      = posLit(ctx.addVar(VarType::atom));
    auto          b      = posLit(ctx.addVar(VarType::atom));
    auto          c      = posLit(ctx.addVar(VarType::atom));
    auto          d      = posLit(ctx.addVar(VarType::atom));
    auto          e      = posLit(ctx.addVar(VarType::atom));
    auto          f      = posLit(ctx.addVar(VarType::atom));
    ctx.startAddConstraints(10);
    WeightLitVec wlits;
    wlits.push_back(WeightLiteral{a, 4});
    wlits.push_back(WeightLiteral{~b, 2});
    wlits.push_back(WeightLiteral{~c, 1});
    wlits.push_back(WeightLiteral{d, 1});
    SECTION("testAssertWeightTriviallySat") {
        wlits.assign(1, WeightLiteral{a, 2});
        REQUIRE(impLevel(solver, body, wlits, 0) == 0);
        REQUIRE(impLevel(solver, body, wlits, 0, WeightConstraint::create_only_btb) == UINT32_MAX);
        REQUIRE(impLevel(solver, body, wlits, 0, WeightConstraint::create_only_bfb) == 0);
        REQUIRE(newWeightConstraint(ctx, body, wlits, 0));
        REQUIRE(solver.isTrue(body));
    }
    SECTION("testAssertWeightTriviallyUnSat") {
        wlits.assign(1, WeightLiteral{a, 2});
        REQUIRE(impLevel(solver, body, wlits, 3) == 0);
        REQUIRE(impLevel(solver, body, wlits, 3, WeightConstraint::create_only_btb) == 0);
        REQUIRE(impLevel(solver, body, wlits, 3, WeightConstraint::create_only_bfb) == UINT32_MAX);
        REQUIRE(newWeightConstraint(ctx, body, wlits, 3));
        REQUIRE(solver.isFalse(body));
    }
    SECTION("testAssertWeightNotSoTriviallySat") {
        solver.force(wlits[1].lit, nullptr);
        REQUIRE(impLevel(solver, body, wlits, 2) == 0);
        REQUIRE(newWeightConstraint(ctx, body, wlits, 2));
        REQUIRE(solver.isTrue(body));
    }
    SECTION("testAssertWeightNotSoTriviallyUnSat") {
        solver.force(~wlits[0].lit, nullptr);
        solver.force(~wlits[2].lit, nullptr);
        REQUIRE(impLevel(solver, body, wlits, 4) == 0);
        REQUIRE(newWeightConstraint(ctx, body, wlits, 4));
        REQUIRE(solver.isTrue(~body));
    }
    SECTION("testTrivialBackpropTrue") {
        solver.force(body, nullptr);
        REQUIRE(impLevel(solver, body, wlits, 7) == 0);
        REQUIRE(impLevel(solver, body, wlits, 7, WeightConstraint::create_only_bfb) == UINT32_MAX);
        REQUIRE(newWeightConstraint(ctx, body, wlits, 7));
        REQUIRE(ctx.numConstraints() == 1);
        REQUIRE(solver.isTrue(a));
        REQUIRE(solver.isTrue(~b));
        solver.propagate();
        solver.assume(~wlits[0].lit) && solver.propagate();
        REQUIRE(solver.isTrue(wlits[1].lit));
    }
    SECTION("testTrivialBackpropFalseWeight") {
        solver.force(~body, nullptr);
        REQUIRE(impLevel(solver, body, wlits, 2) == 0);
        REQUIRE(impLevel(solver, body, wlits, 2, WeightConstraint::create_only_btb) == UINT32_MAX);
        REQUIRE(newWeightConstraint(ctx, body, wlits, 2));
        REQUIRE(ctx.numConstraints() == 1);
        REQUIRE(solver.isFalse(a));
        REQUIRE(solver.isFalse(~b));
    }
    SECTION("testWeightReasonAfterBackprop") {
        REQUIRE(newWeightConstraint(ctx, body, wlits, 3));
        REQUIRE(impLevel(solver, body, wlits, 3) == UINT32_MAX);

        solver.assume(~body);
        REQUIRE(impLevel(solver, body, wlits, 3) == 1);
        REQUIRE(solver.propagate());
        REQUIRE(solver.isTrue(~a));

        solver.assume(d);
        REQUIRE(impLevel(solver, body, wlits, 3) == 2);
        solver.propagate();
        REQUIRE(solver.isTrue(b));
        LitVec r;
        solver.reason(~a, r);
        REQUIRE((r.size() == 1 && r[0] == ~body));
        solver.reason(b, r);
        REQUIRE((r.size() == 2 && r[0] == ~body && r[1] == d));
        solver.undoUntil(solver.decisionLevel() - 1);
        solver.reason(~a, r);
        REQUIRE((r.size() == 1 && r[0] == ~body));
        solver.undoUntil(solver.decisionLevel() - 1);
    }

    SECTION("testOnlyBTB") {
        ctx.setConcurrency(2);
        wlits.clear();
        wlits.push_back(WeightLiteral{a, 1});
        wlits.push_back(WeightLiteral{b, 1});
        wlits.push_back(WeightLiteral{c, 1});
        wlits.push_back(WeightLiteral{d, 1});
        auto res = WeightConstraint::create(solver, body, wlits, 2, WeightConstraint::create_only_btb);
        REQUIRE(res.local);
        REQUIRE(res.local->bound() == (4 - 2) + 1);
        ctx.endInit(true);
        for (auto i : irange(2u)) {
            INFO("Solver " << i);
            Solver*     s   = ctx.solver(i);
            Constraint* con = s->constraints()[0];
            CHECK(dynamic_cast<WeightConstraint*>(con));
            CHECK(s->hasWatch(body, con));
            CHECK_FALSE(s->hasWatch(~body, con));
            for (const auto& [lit, _] : wlits) {
                CHECK_FALSE(s->hasWatch(lit, con));
                CHECK(s->hasWatch(~lit, con));
            }

            s->assume(a) && s->propagate();
            s->assume(b) && s->propagate();
            CHECK(impLevel(*s, body, wlits, 2, WeightConstraint::create_only_btb) == UINT32_MAX);
            // ftb_bfb not added
            CHECK(s->value(body.var()) == value_free);
            s->undoUntil(0);
            s->assume(~a) && s->propagate();
            s->assume(~b) && s->propagate();
            auto dl = s->decisionLevel();
            s->assume(body);
            CHECK(impLevel(*s, body, wlits, 2, WeightConstraint::create_only_btb) == s->decisionLevel());
            s->propagate();
            CHECK((s->isTrue(c) && s->isTrue(d)));
            s->undoUntil(dl);
            s->assume(~c);
            CHECK(impLevel(*s, body, wlits, 2, WeightConstraint::create_only_btb) == s->decisionLevel());
            s->propagate();
            CHECK(s->isFalse(body));
        }
    }
    SECTION("testOnlyBFB") {
        ctx.setConcurrency(2);
        wlits.clear();
        wlits.push_back(WeightLiteral{a, 1});
        wlits.push_back(WeightLiteral{b, 1});
        wlits.push_back(WeightLiteral{c, 1});
        wlits.push_back(WeightLiteral{d, 1});
        auto res = WeightConstraint::create(solver, body, wlits, 2, WeightConstraint::create_only_bfb);
        REQUIRE(res.local);
        REQUIRE(res.local->bound() == 2);
        ctx.endInit(true);
        for (auto i : irange(2u)) {
            INFO("Solver " << i);
            Solver*     s   = ctx.solver(i);
            Constraint* con = s->constraints()[0];
            CHECK(dynamic_cast<WeightConstraint*>(con));
            CHECK_FALSE(s->hasWatch(body, con));
            CHECK(s->hasWatch(~body, con));
            for (const auto& [lit, _] : wlits) {
                CHECK(s->hasWatch(lit, con));
                CHECK_FALSE(s->hasWatch(~lit, con));
            }
            s->assume(a) && s->propagate();
            auto dl = s->decisionLevel();
            s->assume(b);
            CHECK(impLevel(*s, body, wlits, 2, WeightConstraint::create_only_bfb) == s->decisionLevel());
            s->propagate();
            CHECK(s->isTrue(body));
            s->undoUntil(dl);
            s->assume(~body);
            CHECK(impLevel(*s, body, wlits, 2, WeightConstraint::create_only_bfb) == s->decisionLevel());
            s->propagate();
            CHECK((s->isFalse(b) && s->isFalse(c) && s->isFalse(d)));
            s->undoUntil(0);
            s->assume(~a) && s->propagate();
            s->assume(~b) && s->propagate();
            s->assume(~b) && s->propagate();
            CHECK(impLevel(*s, body, wlits, 2, WeightConstraint::create_only_bfb) == UINT32_MAX);
            CHECK(s->value(body.var()) == value_free);
        }
    }

    SECTION("testSimplifyWeight") {
        wlits[2].weight = 2;
        wlits.push_back(WeightLiteral{e, 1});
        wlits.push_back(WeightLiteral{f, 1});
        REQUIRE(newWeightConstraint(ctx, body, wlits, 2));
        ctx.addUnary(body);
        ctx.addUnary(~a);
        ctx.addUnary(~d);
        ctx.addUnary(~e);
        ctx.addUnary(~f);
        solver.simplify();
        REQUIRE(solver.value(b.var()) == value_free);
        solver.assume(c);
        solver.propagate();
        REQUIRE(solver.isTrue(~b));
        LitVec out;
        solver.reason(~b, out);
        REQUIRE((out.size() == 1 && out[0] == c));
    }

    SECTION("test propagate") {
        LitVec assume, expect;
        SECTION("weight forward true") {
            expect.push_back(body);
            SECTION("with max weight") { assume.push_back(a); }
            SECTION("with med weight") {
                assume.push_back(~b);
                assume.push_back(~c);
            }
            SECTION("with min weight") {
                assume.push_back(~b);
                assume.push_back(d);
            }
        }
        SECTION("weight forward false") {
            assume.push_back(~a);
            assume.push_back(b);
            expect.push_back(~body);
        }
        REQUIRE(checkImpLevel(solver, body, wlits, 3, assume));
        REQUIRE(newWeightConstraint(ctx, body, wlits, 3));
        REQUIRE(checkPropagate(solver, assume, expect));
    }

    SECTION("testWeightBackwardTrue") {
        REQUIRE(newWeightConstraint(ctx, body, wlits, 3));
        solver.assume(~a);
        solver.force(body, nullptr);
        REQUIRE(impLevel(solver, body, wlits, 3) == solver.decisionLevel());
        REQUIRE(solver.propagate());
        REQUIRE(solver.isTrue(~b));
        REQUIRE(value_free == solver.value(c.var()));
        LitVec r;
        solver.reason(~b, r);
        REQUIRE(r.size() == 2);
        REQUIRE(contains(r, ~a));
        REQUIRE(contains(r, body));

        solver.assume(~d);
        REQUIRE(impLevel(solver, body, wlits, 3) == solver.decisionLevel());
        REQUIRE(solver.propagate());
        REQUIRE(solver.isTrue(~c));

        solver.reason(~c, r);
        REQUIRE(r.size() == 3);
        REQUIRE(contains(r, ~a));
        REQUIRE(contains(r, body));
        REQUIRE(contains(r, ~d));

        solver.undoUntil(solver.decisionLevel() - 1);
        solver.reason(~b, r);
        REQUIRE(r.size() == 2);
        REQUIRE(contains(r, ~a));
        REQUIRE(contains(r, body));
    }

    SECTION("testWeightBackwardFalse") {
        REQUIRE(newWeightConstraint(ctx, body, wlits, 3));
        solver.assume(~body);
        REQUIRE(impLevel(solver, body, wlits, 3) == solver.decisionLevel());
        REQUIRE(solver.propagate());
        REQUIRE(solver.isTrue(~a));
        LitVec r;
        solver.reason(~a, r);
        REQUIRE(r.size() == 1);
        REQUIRE(contains(r, ~body));

        solver.force(~b, nullptr);
        REQUIRE(impLevel(solver, body, wlits, 3) == solver.decisionLevel());
        REQUIRE(solver.propagate());
        REQUIRE(solver.isTrue(c));
        REQUIRE(solver.isTrue(~d));

        LitVec r2;
        solver.reason(c, r);
        solver.reason(~d, r2);
        REQUIRE(r == r2);
        REQUIRE(r.size() == 2);
        REQUIRE(contains(r, ~body));
        REQUIRE(contains(r, ~b));
    }

    SECTION("testWeightConflict") {
        LitVec assume;
        assume.push_back(body);
        assume.push_back(~a);
        assume.push_back(b);
        REQUIRE(newWeightConstraint(ctx, body, wlits, 3));
        ranges::sort(assume);
        do {
            REQUIRE(solver.assume(assume[0]));
            for (auto i : irange(1u, size32(assume))) { REQUIRE(solver.force(assume[i], nullptr)); }
            REQUIRE(impLevel(solver, body, wlits, 3) == solver.decisionLevel());
            REQUIRE_FALSE(solver.propagate());
            solver.undoUntil(0);
        } while (ranges::next_permutation(assume).found);
    }

    SECTION("testCloneWeight") {
        ctx.setConcurrency(2);
        REQUIRE(newWeightConstraint(ctx, body, wlits, 3));
        solver.force(~a, nullptr);
        auto& solver2 = ctx.pushSolver();
        ctx.endInit(true);

        REQUIRE(solver2.numConstraints() == 1);

        REQUIRE((solver2.numWatches(a) == 0 && solver2.numWatches(~a) == 0));
        solver2.assume(body);
        solver2.propagate();
        solver2.assume(~d);
        solver2.propagate();
        REQUIRE(solver2.isTrue(~b));
        REQUIRE(solver2.isTrue(~c));
        LitVec out;
        solver2.reason(~b, out);
        REQUIRE(contains(out, body));
        REQUIRE(contains(out, ~a));
        REQUIRE_FALSE(contains(out, ~d));
        out.clear();
        solver2.reason(~c, out);
        REQUIRE(contains(out, ~d));
    }

    SECTION("testCloneWeightShared") {
        ctx.setConcurrency(2);
        ctx.setShareMode(ContextParams::share_problem);
        REQUIRE(newWeightConstraint(ctx, body, wlits, 3));
        solver.force(~a, nullptr);
        auto& solver2 = ctx.pushSolver();
        ctx.endInit(true);

        REQUIRE(solver2.numConstraints() == 1);

        REQUIRE((solver2.numWatches(a) == 0 && solver2.numWatches(~a) == 0));
        solver2.assume(body);
        solver2.propagate();
        solver2.assume(~d);
        solver2.propagate();
        REQUIRE(solver2.isTrue(~b));
        REQUIRE(solver2.isTrue(~c));
        LitVec out;
        solver2.reason(~b, out);
        REQUIRE(contains(out, body));
        REQUIRE(contains(out, ~a));
        REQUIRE_FALSE(contains(out, ~d));
        out.clear();
        solver2.reason(~c, out);
        REQUIRE(contains(out, ~d));
    }

    SECTION("testAddOnLevel") {
        ctx.endInit(true);
        auto  sz = size32(wlits) + 1;
        auto& s  = *ctx.master();
        s.pushRoot(f);
        auto res = WeightConstraint::create(s, body, wlits, 2, WeightConstraint::create_no_add);
        REQUIRE((res.ok() && res.local != nullptr));
        REQUIRE((res.local->size() == sz && wlits.size() == sz - 1));
        s.force(body);
        s.force(~wlits[0].lit);
        s.force(~wlits[1].lit, nullptr);
        s.propagate();
        REQUIRE((s.isTrue(wlits[2].lit) && s.isTrue(wlits[3].lit)));
        res.local->destroy(&s, true);
    }
    SECTION("testAddPBOnLevel") {
        ctx.endInit(true);
        auto& s = *ctx.master();
        s.pushRoot(f);
        auto* wc = WeightConstraint::create(s, lit_true, wlits, 2, WeightConstraint::create_no_add).local;
        wc->destroy(&s, true);
        REQUIRE_FALSE(s.hasUndoWatch(s.decisionLevel(), wc));
    }
    SECTION("testIntegrateRoot") {
        ctx.endInit(true);
        auto& s = *ctx.master();
        s.pushRoot(~c);
        s.pushRoot(d);
        auto* wc = WeightConstraint::create(s, body, wlits, 3, WeightConstraint::create_no_add).local;
        REQUIRE(wc->bound() == 1);
        REQUIRE(s.hasUndoWatch(2, wc));
        REQUIRE(s.hasUndoWatch(1, wc));
        wc->destroy(&s, true);
        REQUIRE_FALSE(s.hasUndoWatch(1, wc));
    }
    SECTION("testIntegrateRoot2") {
        ctx.endInit(true);
        auto& s = *ctx.master();
        s.force(e) && s.propagate();
        s.force(f) && s.propagate();
        s.pushRoot(~c);
        s.pushRoot(d);
        auto* wc = WeightConstraint::create(s, body, wlits, 3, WeightConstraint::create_no_add).local;
        REQUIRE(s.hasUndoWatch(2, wc));
        REQUIRE(s.hasUndoWatch(1, wc));
        wc->destroy(&s, true);
        REQUIRE_FALSE(s.hasUndoWatch(1, wc));
    }
    SECTION("testCreateSat") {
        ctx.endInit(true);
        auto& s = *ctx.master();

        s.force(wlits[0].lit);
        s.force(wlits[1].lit);
        auto res = WeightConstraint::create(s, body, wlits, 2, WeightConstraint::create_no_add);
        REQUIRE((res.ok() && res.local == nullptr));
        REQUIRE(s.isTrue(body));
        s.propagate();
        REQUIRE(s.isTrue(body));
        while (not wlits.empty()) {
            REQUIRE((s.force(~wlits.back().lit) && s.propagate()));
            wlits.pop_back();
        }
    }
    SECTION("testCreateSatOnRoot") {
        ctx.endInit(true);
        auto& s = *ctx.master();
        s.pushRoot(f);
        REQUIRE(s.rootLevel() == 1);
        s.force(a, nullptr);
        s.force(b, nullptr);
        s.propagate();
        wlits.clear();
        wlits.push_back(WeightLiteral{a, 1});
        wlits.push_back(WeightLiteral{b, 1});
        wlits.push_back(WeightLiteral{c, 1});
        wlits.push_back(WeightLiteral{d, 1});
        auto rep = WeightLitsRep::create(s, wlits, 2);
        auto res = WeightConstraint::create(s, body, rep, WeightConstraint::create_no_add);
        REQUIRE((res.ok() && res.local));
        REQUIRE(s.isTrue(body));
        REQUIRE(s.reason(body) == res.local);
        REQUIRE(res.local->bound() == 0);
        s.popRootLevel(1);
        REQUIRE(s.value(body.var()) == value_free);
        res.local->destroy(&s, true);
    }
    SECTION("testCreateSatOnRootNoProp") {
        ctx.endInit(true);
        auto& s = *ctx.master();
        s.pushRoot(f);
        REQUIRE(s.rootLevel() == 1);
        s.force(a, nullptr);
        s.force(b, nullptr);
        wlits.clear();
        wlits.push_back(WeightLiteral{a, 1});
        wlits.push_back(WeightLiteral{b, 1});
        wlits.push_back(WeightLiteral{c, 1});
        wlits.push_back(WeightLiteral{d, 1});
        auto rep = WeightLitsRep::create(s, wlits, 2);
        auto res = WeightConstraint::create(s, body, rep, WeightConstraint::create_no_add);
        REQUIRE((res.ok() && res.local));
        REQUIRE_FALSE(s.isTrue(body));
        REQUIRE(s.propagate());
        REQUIRE(s.isTrue(body));
        REQUIRE(s.reason(body) == res.local);
        s.popRootLevel(1);
        REQUIRE(s.value(body.var()) == value_free);
        res.local->destroy(&s, true);
    }
    SECTION("testMergeNegativeWeight") {
        wlits.clear();
        wlits.push_back(WeightLiteral{a, -1});
        wlits.push_back(WeightLiteral{a, -1});
        wlits.push_back(WeightLiteral{b, -2});
        WeightLitsRep rep = WeightLitsRep::create(*ctx.master(), wlits, -2);
        REQUIRE(rep.size == 2);
        REQUIRE(rep.bound == 1);
        REQUIRE(rep.reach == 2);
        REQUIRE(rep.lits[0].weight == 1);
        REQUIRE(rep.lits[1].weight == 1);
    }

    SECTION("testCreateWithBacktrack") {
        ctx.endInit(true);
        wlits.clear();
        wlits.push_back(WeightLiteral{a, 3});
        wlits.push_back(WeightLiteral{b, 1});
        wlits.push_back(WeightLiteral{c, 1});
        wlits.push_back(WeightLiteral{d, 1});
        solver.assume(a) && solver.propagate();
        REQUIRE(solver.force(~e, Antecedent(a)));
        REQUIRE(solver.propagate());
        solver.assume(body) && solver.propagate();
        REQUIRE(solver.force(~f, Antecedent(a, body)));
        REQUIRE(solver.decisionLevel() == 2);
        auto* wc  = WeightConstraint::create(solver, body, wlits, 3, WeightConstraint::create_no_add).local;
        auto  ptr = std::unique_ptr<Constraint, DestroyObject>(wc);
        if (solver.decisionLevel() == 2) {
            solver.undoUntil(1);
            solver.propagate();
        }
        REQUIRE(solver.decisionLevel() == 1);
        REQUIRE(solver.isTrue(a));
        REQUIRE(solver.isTrue(body));
    }
    SECTION("createAssertingBelowRoot") {
        ctx.endInit(true);
        wlits.clear();
        wlits.push_back(WeightLiteral{a, 3});
        wlits.push_back(WeightLiteral{b, 1});
        wlits.push_back(WeightLiteral{c, 1});
        wlits.push_back(WeightLiteral{d, 1});
        solver.pushRoot(a);
        solver.pushRoot(~e);
        solver.assume(body) && solver.propagate();
        REQUIRE(solver.force(~f, Antecedent(a, body)));
        REQUIRE(solver.decisionLevel() == 3);
        REQUIRE(solver.rootLevel() == 2);
        auto* wc  = WeightConstraint::create(solver, body, wlits, 3, WeightConstraint::create_no_add).local;
        auto  ptr = std::unique_ptr<Constraint, DestroyObject>(wc);
        REQUIRE(solver.decisionLevel() == 2);
        REQUIRE(solver.isTrue(a));
        REQUIRE(solver.isTrue(body));
        solver.popRootLevel(1);
        REQUIRE(solver.isTrue(a));
        REQUIRE(solver.isTrue(body));
    }

    SECTION("noCreateUnsat") {
        wlits.assign({{b, 1}, {a, 2}});
        auto* wc = WeightConstraint::create(solver, lit_false, wlits, 2, WeightConstraint::create_no_add).local;
        REQUIRE(wc == nullptr);
        REQUIRE(solver.isTrue(~a));
    }
}
} // namespace Clasp::Test
