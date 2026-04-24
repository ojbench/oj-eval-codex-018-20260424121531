/**
 * @file parser.cpp
 * @brief Parsing implementation for Scheme syntax tree to expression tree conversion
 * 
 * This file implements the parsing logic that converts syntax trees into
 * expression trees that can be evaluated.
 * primitive operations, and function applications.
 */

#include "RE.hpp"
#include "Def.hpp"
#include "syntax.hpp"
#include "value.hpp"
#include "expr.hpp"
#include <map>
#include <string>
#include <iostream>

#define mp make_pair
using std::string;
using std::vector;
using std::pair;

extern std::map<std::string, ExprType> primitives;
extern std::map<std::string, ExprType> reserved_words;

/**
 * @brief Default parse method (should be overridden by subclasses)
 */
Expr Syntax::parse(Assoc &env) {
    throw RuntimeError("Unimplemented parse method");
}

Expr Number::parse(Assoc &env) {
    return Expr(new Fixnum(n));
}

Expr RationalSyntax::parse(Assoc &env) {
    return Expr(new RationalNum(numerator, denominator));
}

Expr SymbolSyntax::parse(Assoc &env) {
    return Expr(new Var(s));
}

Expr StringSyntax::parse(Assoc &env) {
    return Expr(new StringExpr(s));
}

Expr TrueSyntax::parse(Assoc &env) {
    return Expr(new True());
}

Expr FalseSyntax::parse(Assoc &env) {
    return Expr(new False());
}

Expr List::parse(Assoc &env) {
    if (stxs.empty()) {
        return Expr(new Quote(Syntax(new List())));
    }

    //TODO: check if the first element is a symbol
    //If not, use Apply function to package to a closure;
    //If so, find whether it's a variable or a keyword;
    SymbolSyntax *id = dynamic_cast<SymbolSyntax*>(stxs[0].get());
    if (id == nullptr) {
        // First element is not a symbol: treat as application
        Expr rator = stxs[0]->parse(env);
        std::vector<Expr> rands;
        for (size_t i = 1; i < stxs.size(); ++i) {
            rands.push_back(stxs[i]->parse(env));
        }
        return Expr(new Apply(rator, rands));
    }else{
    string op = id->s;
    if (find(op, env).get() != nullptr) {
        // Variable function application
        std::vector<Expr> rands;
        for (size_t i = 1; i < stxs.size(); ++i) rands.push_back(stxs[i]->parse(env));
        return Expr(new Apply(Expr(new Var(op)), rands));
    }
    if (primitives.count(op) != 0) {
        vector<Expr> parameters;
        for (size_t i = 1; i < stxs.size(); ++i) parameters.push_back(stxs[i]->parse(env));
        
        ExprType op_type = primitives[op];
        if (op_type == E_PLUS) {
            if (parameters.size() == 2) {
                return Expr(new Plus(parameters[0], parameters[1])); 
            } else {
                throw RuntimeError("Wrong number of arguments for +");
            }
        } else if (op_type == E_MINUS) {
            if (parameters.size() == 2) return Expr(new Minus(parameters[0], parameters[1]));
            else throw RuntimeError("Wrong number of arguments for -");
        } else if (op_type == E_MUL) {
            if (parameters.size() == 2) return Expr(new Mult(parameters[0], parameters[1]));
            else throw RuntimeError("Wrong number of arguments for *");
        }  else if (op_type == E_DIV) {
            if (parameters.size() == 2) return Expr(new Div(parameters[0], parameters[1]));
            else throw RuntimeError("Wrong number of arguments for /");
        } else if (op_type == E_MODULO) {
            if (parameters.size() != 2) {
                throw RuntimeError("Wrong number of arguments for modulo");
            }
            return Expr(new Modulo(parameters[0], parameters[1]));
        } else if (op_type == E_LIST) {
            return Expr(new ListFunc(parameters));
        } else if (op_type == E_LT) {
            if (parameters.size() == 2) return Expr(new Less(parameters[0], parameters[1]));
            else return Expr(new LessVar(parameters));
        } else if (op_type == E_LE) {
            if (parameters.size() == 2) return Expr(new LessEq(parameters[0], parameters[1]));
            else return Expr(new LessEqVar(parameters));
        } else if (op_type == E_EQ) {
            if (parameters.size() == 2) return Expr(new Equal(parameters[0], parameters[1]));
            else return Expr(new EqualVar(parameters));
        } else if (op_type == E_GE) {
            if (parameters.size() == 2) return Expr(new GreaterEq(parameters[0], parameters[1]));
            else return Expr(new GreaterEqVar(parameters));
        } else if (op_type == E_GT) {
            if (parameters.size() == 2) return Expr(new Greater(parameters[0], parameters[1]));
            else return Expr(new GreaterVar(parameters));
        } else if (op_type == E_AND) {
            return Expr(new AndVar(parameters));
        } else if (op_type == E_OR) {
            return Expr(new OrVar(parameters));
        } else {
            // Other primitives treated as unary/binary/variadic in evaluation
            switch (op_type) {
                case E_CONS:
                    if (parameters.size() != 2) throw RuntimeError("Wrong number of arguments for cons");
                    return Expr(new Cons(parameters[0], parameters[1]));
                case E_CAR:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for car");
                    return Expr(new Car(parameters[0]));
                case E_CDR:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for cdr");
                    return Expr(new Cdr(parameters[0]));
                case E_NOT:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for not");
                    return Expr(new Not(parameters[0]));
                case E_EQQ:
                    if (parameters.size() != 2) throw RuntimeError("Wrong number of arguments for eq?");
                    return Expr(new IsEq(parameters[0], parameters[1]));
                case E_BOOLQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for boolean?");
                    return Expr(new IsBoolean(parameters[0]));
                case E_INTQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for number?");
                    return Expr(new IsFixnum(parameters[0]));
                case E_NULLQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for null?");
                    return Expr(new IsNull(parameters[0]));
                case E_PAIRQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for pair?");
                    return Expr(new IsPair(parameters[0]));
                case E_PROCQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for procedure?");
                    return Expr(new IsProcedure(parameters[0]));
                case E_SYMBOLQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for symbol?");
                    return Expr(new IsSymbol(parameters[0]));
                case E_LISTQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for list?");
                    return Expr(new IsList(parameters[0]));
                case E_STRINGQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for string?");
                    return Expr(new IsString(parameters[0]));
                case E_DISPLAY:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for display");
                    return Expr(new Display(parameters[0]));
                default:
                    break;
            }
        }
    }

    if (reserved_words.count(op) != 0) {
    	switch (reserved_words[op]) {
			case E_BEGIN: {
                    std::vector<Expr> es;
                    for (size_t i = 1; i < stxs.size(); ++i) es.push_back(stxs[i]->parse(env));
                    return Expr(new Begin(es));
                }
                case E_QUOTE: {
                    if (stxs.size() != 2) throw RuntimeError("Wrong number of arguments for quote");
                    return Expr(new Quote(stxs[1]));
                }
                case E_IF: {
                    if (stxs.size() != 4) throw RuntimeError("Wrong number of arguments for if");
                    return Expr(new If(stxs[1]->parse(env), stxs[2]->parse(env), stxs[3]->parse(env)));
                }
                case E_COND: {
                    // (cond (p1 e1 ...) (p2 e2 ...) ... (else e...))
                    std::vector<std::vector<Expr>> clauses;
                    for (size_t i = 1; i < stxs.size(); ++i) {
                        List* lst = dynamic_cast<List*>(stxs[i].get());
                        if (!lst) throw RuntimeError("cond clause must be a list");
                        std::vector<Expr> clause;
                        for (auto &sub : lst->stxs) clause.push_back(sub->parse(env));
                        clauses.push_back(clause);
                    }
                    return Expr(new Cond(clauses));
                }
                case E_LAMBDA: {
                    if (stxs.size() < 3) throw RuntimeError("lambda needs params and body");
                    // params is a list of symbols
                    List* params_list = dynamic_cast<List*>(stxs[1].get());
                    if (!params_list) throw RuntimeError("lambda parameters must be a list");
                    std::vector<std::string> params;
                    for (auto &p : params_list->stxs) {
                        auto* sym = dynamic_cast<SymbolSyntax*>(p.get());
                        if (!sym) throw RuntimeError("lambda param must be symbol");
                        params.push_back(sym->s);
                    }
                    // Body: if multiple expressions, wrap with Begin
                    Expr body = stxs[2]->parse(env);
                    if (stxs.size() > 3) {
                        std::vector<Expr> es;
                        es.push_back(body);
                        for (size_t i = 3; i < stxs.size(); ++i) es.push_back(stxs[i]->parse(env));
                        body = Expr(new Begin(es));
                    }
                    return Expr(new Lambda(params, body));
                }
                case E_DEFINE: {
                    if (stxs.size() < 3) throw RuntimeError("define needs 2+ parts");
                    // Two forms: (define var expr) or (define (fname args...) body...)
                    if (auto* sym = dynamic_cast<SymbolSyntax*>(stxs[1].get())) {
                        return Expr(new Define(sym->s, stxs[2]->parse(env)));
                    } else if (auto* lst = dynamic_cast<List*>(stxs[1].get())) {
                        if (lst->stxs.empty()) throw RuntimeError("define function empty name");
                        auto* fname = dynamic_cast<SymbolSyntax*>(lst->stxs[0].get());
                        if (!fname) throw RuntimeError("define function name must be symbol");
                        std::vector<std::string> params;
                        for (size_t i = 1; i < lst->stxs.size(); ++i) {
                            auto* ps = dynamic_cast<SymbolSyntax*>(lst->stxs[i].get());
                            if (!ps) throw RuntimeError("define param must be symbol");
                            params.push_back(ps->s);
                        }
                        // body
                        Expr body = stxs[2]->parse(env);
                        if (stxs.size() > 3) {
                            std::vector<Expr> es;
                            es.push_back(body);
                            for (size_t i = 3; i < stxs.size(); ++i) es.push_back(stxs[i]->parse(env));
                            body = Expr(new Begin(es));
                        }
                        return Expr(new Define(fname->s, Expr(new Lambda(params, body))));
                    } else {
                        throw RuntimeError("Invalid define form");
                    }
                }
                case E_LET: {
                    if (stxs.size() < 3) throw RuntimeError("let needs bindings and body");
                    auto* binds = dynamic_cast<List*>(stxs[1].get());
                    if (!binds) throw RuntimeError("let bindings must be a list");
                    std::vector<std::pair<std::string, Expr>> bindlist;
                    for (auto &b : binds->stxs) {
                        auto* pairlst = dynamic_cast<List*>(b.get());
                        if (!pairlst || pairlst->stxs.size() != 2) throw RuntimeError("let binding must be (name expr)");
                        auto* name = dynamic_cast<SymbolSyntax*>(pairlst->stxs[0].get());
                        if (!name) throw RuntimeError("let bind name must be symbol");
                        bindlist.push_back({name->s, pairlst->stxs[1]->parse(env)});
                    }
                    // body wrap begin if multiple
                    Expr body = stxs[2]->parse(env);
                    if (stxs.size() > 3) { std::vector<Expr> es; es.push_back(body); for (size_t i = 3; i < stxs.size(); ++i) es.push_back(stxs[i]->parse(env)); body = Expr(new Begin(es)); }
                    return Expr(new Let(bindlist, body));
                }
                case E_LETREC: {
                    if (stxs.size() < 3) throw RuntimeError("letrec needs bindings and body");
                    auto* binds = dynamic_cast<List*>(stxs[1].get());
                    if (!binds) throw RuntimeError("letrec bindings must be a list");
                    std::vector<std::pair<std::string, Expr>> bindlist;
                    for (auto &b : binds->stxs) {
                        auto* pairlst = dynamic_cast<List*>(b.get());
                        if (!pairlst || pairlst->stxs.size() != 2) throw RuntimeError("letrec binding must be (name expr)");
                        auto* name = dynamic_cast<SymbolSyntax*>(pairlst->stxs[0].get());
                        if (!name) throw RuntimeError("letrec bind name must be symbol");
                        bindlist.push_back({name->s, pairlst->stxs[1]->parse(env)});
                    }
                    Expr body = stxs[2]->parse(env);
                    if (stxs.size() > 3) { std::vector<Expr> es; es.push_back(body); for (size_t i = 3; i < stxs.size(); ++i) es.push_back(stxs[i]->parse(env)); body = Expr(new Begin(es)); }
                    return Expr(new Letrec(bindlist, body));
                }
                case E_SET: {
                    if (stxs.size() != 3) throw RuntimeError("set! needs name and value");
                    auto* sym = dynamic_cast<SymbolSyntax*>(stxs[1].get());
                    if (!sym) throw RuntimeError("set! target must be symbol");
                    return Expr(new Set(sym->s, stxs[2]->parse(env)));
                }
        default:
            throw RuntimeError("Unknown reserved word: " + op);
    	}
    }

    //default: use Apply to be an expression
    //TODO: TO COMPLETE THE PARSER LOGIC
    {
        std::vector<Expr> rands;
        for (size_t i = 1; i < stxs.size(); ++i) rands.push_back(stxs[i]->parse(env));
        return Expr(new Apply(Expr(new Var(op)), rands));
    }
}
}
